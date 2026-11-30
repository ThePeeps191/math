// check.cpp -- independent checker for MMSCERT version 1 certificate sets.
// Written from ../notes/CERT_SPEC.md only.  This file is the trusted base.
//
//   check [-j N] <directory> <n> <k> <t>
//   check --count <n> <k>        test hook: |U(G)| for families read from stdin
//
// Build:  g++-16 -O3 -march=native -std=c++20 -o check check.cpp
//
// Exit status: 0 = verified (and the last line of stdout is "VERIFIED ...");
//              1 = certificate set rejected;  2 = usage or environment error.
//
// Every failure, including any resource limit or exception, rejects.  There is
// no floating point anywhere.
//
// Strict file grammar (the spec leaves the lexical details open):
//   * only bytes 0x20..0x7e and '\n'; every line, also END, ends with '\n';
//   * tokens separated by exactly one space; no leading/trailing space, no
//     blank lines, no comments; nothing at all after the END line;
//   * integers are plain decimal: no sign, no leading zero;
//   * no line is longer than 4096 bytes.
// Strict directory rule: EVERY entry of the directory (hidden files included)
// must be a regular file holding a valid certificate.
//
// Files are streamed, one buffer per thread.  After a file has been checked
// only its path, the paths of its D leaves and a few counters are kept.
//
// Sections: 1 basics, 2 |U(G)|, 3 one certificate file, 4 completeness of the
// file set, 5 driver.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <exception>
#include <filesystem>
#include <memory>
#include <mutex>
#include <stdexcept>
#include <string>
#include <string_view>
#include <system_error>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

// ===========================================================================
// 1. Basics
// ===========================================================================

namespace fs = std::filesystem;
using u64 = std::uint64_t;
using u8 = std::uint8_t;
using i128 = __int128;
using u128 = unsigned __int128;

// A k-subset of {1..n}, n <= 64: bit (e-1) is set iff e belongs to the set.
using KSet = u64;

// Limits of this implementation.  Exceeding one is an explicit rejection.
constexpr int MAX_N = 64;                         // C(64,32) fits in u64
constexpr u64 MAX_ROWS = 1000000;                 // rows in one F leaf
constexpr int MAX_ANTICHAIN = 4096;               // maximal members of G
constexpr std::size_t MAX_MEMO_STATES = 1u << 21; // per |U(G)| evaluation
constexpr u128 MULT_LIMIT = u128{1} << 100;       // multipliers are below this
constexpr std::size_t MAX_LINE = 4096;            // bytes; legal lines are < 300
constexpr std::size_t READ_BUFFER = 1u << 18;     // must exceed MAX_LINE
constexpr std::size_t MAX_CACHE = 1u << 20;       // entries per cache; beyond: no caching
static_assert(READ_BUFFER > 2 * MAX_LINE);
static_assert(MULT_LIMIT <= u128{1} << 120);      // see parseBelow

struct Reject : std::runtime_error {
    using std::runtime_error::runtime_error;
};

// ===========================================================================
// 2. The primitive |U(G)| = #{ k-sets T : T <= g componentwise, some g in G }
// ===========================================================================
//
// Number the positions 0..k-1.  For a set S of generators let
//
//   f_j(S)[v] = number of tuples v < t_j < t_{j+1} < ... < t_{k-1} such that
//               some g in S has t_i <= g_i for all i >= j.
//
// Choosing t_j = w leaves compatible exactly S_w = { g in S : g_j >= w }, so
//
//   f_j(S)[v] = sum_{w > v} f_{j+1}(S_w)[w]                  (S_w nonempty)
//   f_{k-2}(S)[v] = sum_{w > v} (max{ g_{k-1} : g in S_w } - w)
//
// and |U(G)| = f_0(G)[0].  f_j(S) depends only on the suffixes (g_j..g_{k-1}),
// g in S, and it does not change if a suffix that is componentwise <= another
// one is dropped.  We therefore keep S reduced (maximal suffixes only, one of
// each), which makes many different S coincide, and memoise on (j, reduced S).

template <int W> struct Bits {  // a set of at most 64*W generator indices
    u64 w[W] = {};
    void set(int i) { w[i / 64] |= u64{1} << (i % 64); }
    bool any() const {
        u64 x = 0;
        for (u64 y : w) x |= y;
        return x != 0;
    }
    bool operator==(const Bits&) const = default;
    Bits operator&(const Bits& o) const {
        Bits r;
        for (int i = 0; i < W; ++i) r.w[i] = w[i] & o.w[i];
        return r;
    }
    Bits without(const Bits& o) const {
        Bits r;
        for (int i = 0; i < W; ++i) r.w[i] = w[i] & ~o.w[i];
        return r;
    }
    Bits& operator|=(const Bits& o) {
        for (int i = 0; i < W; ++i) w[i] |= o.w[i];
        return *this;
    }
    template <class F> void forEach(F f) const {
        for (int i = 0; i < W; ++i)
            for (u64 x = w[i]; x != 0; x &= x - 1) f(64 * i + __builtin_ctzll(x));
    }
};

template <int W> class Engine {
    using B = Bits<W>;

public:
    // gen[g*k + j] = element j (increasing in j) of generator g, 0 <= g < m,
    // 1 <= m <= 64*W, 2 <= k.
    u64 run(const u8* gen, int m, int n, int k) {
        gen_ = gen, m_ = m, n_ = n, k_ = k;
        buildTables();
        newMemo();
        B all;
        for (int g = 0; g < m; ++g) all.set(g);
        const B maximal = all.without(dominatedBy(0, all));
        const std::size_t offset = solve(0, maximal);
        return values_[offset];
    }
    std::size_t states() const { return used_; }

private:
    int elem(int g, int j) const { return gen_[g * k_ + j]; }

    // at_[j][v] = { g : g_j = v }.
    // below_[j][g] = the h whose suffix from j is STRICTLY below that of g:
    // componentwise <= and not componentwise >=.  Equal suffixes never drop
    // each other.  (They cannot meet in one state anyway: two generators that
    // agree from position j+1 on are comparable from position j on, so the
    // reduced parent state holds only one of them.)
    void buildTables() {
        const int row = n_ + 1;
        at_.assign(std::size_t(k_) * row, B{});
        for (int g = 0; g < m_; ++g)
            for (int j = 0; j < k_; ++j) at_[j * row + elem(g, j)].set(g);

        below_.assign(std::size_t(k_) * m_, B{});
        le_ = at_, ge_ = at_;  // become {g : g_j <= v} and {g : g_j >= v}
        std::vector<B>& le = le_;
        std::vector<B>& ge = ge_;
        for (int j = 0; j < k_; ++j) {
            for (int v = 1; v <= n_; ++v) le[j * row + v] |= le[j * row + v - 1];
            for (int v = n_ - 1; v >= 0; --v) ge[j * row + v] |= ge[j * row + v + 1];
        }
        B everything;
        for (int g = 0; g < m_; ++g) everything.set(g);
        sufLe_.assign(m_, everything);
        sufGe_.assign(m_, everything);
        for (int j = k_ - 1; j >= 0; --j)
            for (int g = 0; g < m_; ++g) {
                sufLe_[g] = sufLe_[g] & le[j * row + elem(g, j)];  // suffix <= g's
                sufGe_[g] = sufGe_[g] & ge[j * row + elem(g, j)];  // suffix >= g's
                below_[j * m_ + g] = sufLe_[g].without(sufGe_[g]);
            }
    }

    B dominatedBy(int j, const B& s) const {
        B d;
        s.forEach([&](int g) { d |= below_[j * m_ + g]; });
        return d;
    }

    // Returns the offset in values_ of f_j(S)[0..n], for 0 <= j <= k-2.
    std::size_t solve(int j, const B& s) {
        {
            const Slot& hit = table_[probe(j, s)];
            if (hit.epoch == epoch_) return hit.offset;
        }
        u64 f[MAX_N + 1];
        f[n_] = 0;
        if (j == k_ - 2) {
            u8 best[MAX_N + 1] = {};  // best[a] = max g_{k-1} with g_{k-2} = a
            s.forEach([&](int g) {
                const int a = elem(g, j), b = elem(g, j + 1);
                if (b > best[a]) best[a] = u8(b);
            });
            int top = 0;  // max g_{k-1} over {g : g_{k-2} >= w}
            for (int w = n_; w >= 1; --w) {
                if (best[w] > top) top = best[w];
                f[w - 1] = f[w] + (top != 0 ? u64(top - w) : 0);
            }
        } else {
            B alive;      // S_w
            B dominated;  // below some member of S_w, for suffixes from j+1
            B reduced;    // S_w without the dominated ones
            std::size_t child = 0;
            for (int w = n_; w >= 1; --w) {
                const B fresh = s & at_[j * (n_ + 1) + w];
                if (fresh.any()) {
                    alive |= fresh;
                    dominated |= dominatedBy(j + 1, fresh);
                    const B next = alive.without(dominated);
                    if (!(next == reduced)) {
                        reduced = next;
                        child = solve(j + 1, reduced);
                    }
                }
                f[w - 1] = f[w] + (alive.any() ? values_[child + w] : 0);
            }
        }
        return remember(j, s, f);
    }

    // ---- memo: open addressing; an "epoch" stamp makes clearing free -------
    struct Slot {
        B key;
        std::uint32_t level = 0;
        std::uint32_t epoch = 0;
        std::size_t offset = 0;
    };

    void newMemo() {
        if (table_.empty()) table_.assign(1024, Slot{});
        if (++epoch_ == 0) {
            table_.assign(table_.size(), Slot{});
            epoch_ = 1;
        }
        used_ = 0;
        values_.clear();
    }

    // Slot holding (level, key), or the free slot where it belongs.
    std::size_t probe(int level, const B& key) const {
        u64 h = u64(level + 1) * 0x9E3779B97F4A7C15ull;
        for (u64 x : key.w) {
            h = (h ^ x) * 0xBF58476D1CE4E5B9ull;
            h ^= h >> 31;
        }
        const std::size_t mask = table_.size() - 1;
        for (std::size_t i = std::size_t(h) & mask;; i = (i + 1) & mask) {
            const Slot& slot = table_[i];
            if (slot.epoch != epoch_ || (slot.level == std::uint32_t(level) && slot.key == key))
                return i;
        }
    }

    std::size_t remember(int level, const B& key, const u64* f) {
        if (used_ >= MAX_MEMO_STATES) throw Reject("resource limit: |U(G)| memo is too large");
        if (2 * (used_ + 1) > table_.size()) {
            std::vector<Slot> old(2 * table_.size());
            old.swap(table_);
            for (const Slot& slot : old)
                if (slot.epoch == epoch_) table_[probe(int(slot.level), slot.key)] = slot;
        }
        const std::size_t offset = values_.size();
        values_.insert(values_.end(), f, f + n_ + 1);
        table_[probe(level, key)] = Slot{key, std::uint32_t(level), epoch_, offset};
        ++used_;
        return offset;
    }

    const u8* gen_ = nullptr;
    int m_ = 0, n_ = 0, k_ = 0;
    std::vector<B> at_, below_, le_, ge_, sufLe_, sufGe_;
    std::vector<Slot> table_;
    std::vector<u64> values_;
    std::uint32_t epoch_ = 0;
    std::size_t used_ = 0;
};

// Exact |U(G)|.  One object per thread (it only holds reusable scratch memory;
// nothing computed in one call is used in a later one).
class UCounter {
public:
    u64 count(const std::vector<KSet>& family, int n, int k) {
        states_ = 0;
        // Keep only the maximal members (U is unchanged).
        top_.clear();
        int m = 0;
        for (KSet s : family) {
            u8 e[MAX_N];
            int len = 0;
            for (u64 x = s; x != 0; x &= x - 1) e[len++] = u8(__builtin_ctzll(x) + 1);
            if (len != k || e[k - 1] > n) throw std::logic_error("internal: bad k-set");
            bool covered = false;
            for (int g = 0; g < m && !covered; ++g) covered = leq(e, &top_[g * k], k);
            if (covered) continue;
            int kept = 0;
            for (int g = 0; g < m; ++g) {
                if (leq(&top_[g * k], e, k)) continue;
                if (kept != g) std::copy_n(&top_[g * k], k, &top_[kept * k]);
                ++kept;
            }
            top_.resize(std::size_t(kept) * k);
            top_.insert(top_.end(), e, e + k);
            m = kept + 1;
            if (m > MAX_ANTICHAIN) throw Reject("resource limit: antichain of generators too large");
        }
        if (m == 0) return 0;
        if (k == 1) return top_[0];  // the antichain is the single maximum
        const u8* g = top_.data();
        if (m <= 64) return run(e1_, g, m, n, k);
        if (m <= 128) return run(e2_, g, m, n, k);
        if (m <= 256) return run(e4_, g, m, n, k);
        if (m <= 512) return run(e8_, g, m, n, k);
        if (m <= 1024) return run(e16_, g, m, n, k);
        if (m <= 2048) return run(e32_, g, m, n, k);
        static_assert(MAX_ANTICHAIN <= 4096);
        return run(e64_, g, m, n, k);
    }
    std::size_t lastStates() const { return states_; }

private:
    static bool leq(const u8* a, const u8* b, int k) {
        for (int i = 0; i < k; ++i)
            if (a[i] > b[i]) return false;
        return true;
    }
    template <int W> u64 run(Engine<W>& engine, const u8* g, int m, int n, int k) {
        const u64 result = engine.run(g, m, n, k);
        states_ = engine.states();
        return result;
    }
    std::vector<u8> top_;
    std::size_t states_ = 0;
    Engine<1> e1_;
    Engine<2> e2_;
    Engine<4> e4_;
    Engine<8> e8_;
    Engine<16> e16_;
    Engine<32> e32_;
    Engine<64> e64_;
};

// ===========================================================================
// 3. One certificate file
// ===========================================================================

struct Params {
    int n = 0, k = 0;
    u64 t = 0;
};

struct Literal {
    bool plus;  // true: x(E) >= 0;  false: x(E) < 0
    KSet set;
    bool operator==(const Literal&) const = default;
};

// All file paths and all D-leaf paths of the set, with common prefixes stored
// once.  A node stands for exactly one list of literals, and the children of a
// node are looked up by exact comparison, so two paths are equal -- literal for
// literal and in order -- if and only if they end at the same node.
class PathTrie {
public:
    using Node = std::uint32_t;
    static constexpr Node ROOT = 0;  // the empty path
    static constexpr Node NONE = ~Node{0};

    // Appends to `out` the nodes of the paths from+tail[0], from+tail[0..1], ...
    void extend(Node from, const std::vector<Literal>& tail, std::vector<Node>& out) {
        const std::lock_guard<std::mutex> lock(mutex_);
        for (const Literal& lit : tail) {
            if (length_.size() >= NONE) throw Reject("resource limit: too many distinct path prefixes");
            length_.push_back(length_[from] + 1);
            const auto [it, added] = child_.try_emplace(Key{from, lit}, Node(length_.size() - 1));
            if (!added) length_.pop_back();
            from = it->second;
            out.push_back(from);
        }
    }
    // Number of literals.  (Used only after the worker threads have finished.)
    u64 length(Node v) const { return length_[v]; }

private:
    struct Key {
        Node parent;
        Literal lit;
        bool operator==(const Key&) const = default;
    };
    struct Hash {
        std::size_t operator()(const Key& k) const {
            u64 h = (u64(k.parent) * 2 + k.lit.plus) * 0x9E3779B97F4A7C15ull;
            h = (h ^ k.lit.set) * 0xBF58476D1CE4E5B9ull;
            return std::size_t(h ^ (h >> 31));
        }
    };
    std::mutex mutex_;
    std::unordered_map<Key, Node, Hash> child_;
    std::vector<u64> length_{0};
};

struct Delegation {  // one D leaf
    u64 line;
    PathTrie::Node path;  // whole path from the root: the file's P lines, then B edges
};

struct Stats {
    u64 branches = 0, cLeaves = 0, dLeaves = 0, fLeaves = 0, rows = 0, forced = 0, cached = 0, counts = 0;
    void add(const Stats& o) {
        branches += o.branches, cLeaves += o.cLeaves, dLeaves += o.dLeaves, fLeaves += o.fLeaves;
        rows += o.rows, forced += o.forced, cached += o.cached, counts += o.counts;
    }
};

struct FileResult {
    enum Status { NOT_CHECKED, OK, BAD } status = NOT_CHECKED;
    u64 line = 0;
    std::string reason;
    PathTrie::Node path = PathTrie::ROOT;
    u64 pathLength = 0;
    std::vector<Delegation> delegations;
    Stats stats;
};

// Canonical decimal in [0, limit); false if malformed or too large.  Every
// limit used is at most 2^120, and v < limit holds after every digit, so
// v * 10 + 9 can never wrap around in 128 bits.
static bool parseBelow(std::string_view s, u128 limit, u128& out) {
    if (s.empty() || (s.size() > 1 && s[0] == '0')) return false;
    u128 v = 0;
    for (char c : s) {
        if (c < '0' || c > '9') return false;
        const unsigned d = unsigned(c - '0');
        v = v * 10 + d;
        if (v >= limit) return false;
    }
    out = v;
    return true;
}

static bool parseU64(std::string_view s, u64 lo, u64 hi, u64& out) {
    u128 v;
    if (!parseBelow(s, u128{hi} + 1, v) || v < lo) return false;
    out = u64(v);
    return true;
}

// Printable one-line rendering of untrusted text.
static std::string clean(std::string_view s, std::size_t maxLen = 200) {
    std::string r;
    for (char c : s.substr(0, maxLen)) r += (c >= 0x20 && c <= 0x7e) ? c : '?';
    if (s.size() > maxLen) r += "...";
    return r;
}

static std::string showSet(KSet s) {
    std::string r = "{";
    for (u64 x = s; x != 0; x &= x - 1) {
        if (r.size() > 1) r += ' ';
        r += std::to_string(__builtin_ctzll(x) + 1);
    }
    return r + "}";
}

// Reads a file line by line through one fixed-size buffer.  Every line that is
// handed out ended in '\n' and consists of printable ASCII only.
class LineReader {
public:
    explicit LineReader(std::vector<char>& buffer) : buf_(buffer) { buf_.resize(READ_BUFFER); }

    void open(const fs::path& path) {
        file_.reset(std::fopen(path.c_str(), "rb"));
        if (!file_) throw Reject("cannot open file");
    }

    // The next line, without its '\n'; the view is valid until the next call.
    // Returns false only at a clean end of file.
    bool next(std::string_view& line) {
        for (;;) {
            const char* start = buf_.data() + begin_;
            const char* newline = static_cast<const char*>(std::memchr(start, '\n', end_ - begin_));
            const std::size_t length = newline ? std::size_t(newline - start) : end_ - begin_;
            if (length > MAX_LINE) throw Reject("line too long");
            if (newline) {
                line = std::string_view(start, length);
                begin_ += length + 1;
                for (char c : line)
                    if (c < 0x20 || c > 0x7e) throw Reject("illegal byte (only printable ASCII and LF are allowed)");
                return true;
            }
            if (atEnd_) {
                if (length == 0) return false;
                throw Reject("file does not end with a newline (truncated?)");
            }
            // Move the unfinished line to the front and read more after it.
            std::memmove(buf_.data(), start, length);
            begin_ = 0;
            end_ = length;
            const std::size_t got = std::fread(buf_.data() + end_, 1, buf_.size() - end_, file_.get());
            if (std::ferror(file_.get())) throw Reject("read error");
            end_ += got;
            if (got == 0) atEnd_ = true;
        }
    }

private:
    struct Closer {
        void operator()(std::FILE* f) const { std::fclose(f); }
    };
    std::unique_ptr<std::FILE, Closer> file_;
    std::vector<char>& buf_;  // owned by the worker thread, reused across files
    std::size_t begin_ = 0, end_ = 0;
    bool atEnd_ = false;
};

// Shift order on k-sets in bitmask form: is t_j <= g_j for every j?
static bool shiftLeq(KSet t, KSet g) {
    for (; t != 0; t &= t - 1, g &= g - 1)
        if (__builtin_ctzll(t) > __builtin_ctzll(g)) return false;
    return true;
}

// The literals of the current node (the file's P lines plus the enclosing B
// edges), maintained while the tree is walked.  pop() undoes the most recent
// push() that has not been undone, as in a stack.
//
// maximal() is the antichain of maximal members of Pos; U of it is U(Pos).  A
// positive literal opens a new LAYER exactly if it changes U(Pos), and the
// layer records how to undo the change.  From one layer to the next U(Pos) only
// GROWS.  Therefore:
//  * |U(Pos)|, once computed, stays right for as long as its layer exists
//    (positive literals that open no layer leave U(Pos) unchanged);
//  * if |U(Pos + {E})| >= t was verified while layer L was on top, it is also
//    true while any layer above L is on top.  So E may stay "known forced"
//    until L is undone -- and MUST be forgotten when L is undone.
class PathLiterals {
public:
    static constexpr u64 UNKNOWN = ~u64{0};

    PathLiterals() { layers_.push_back({0, {}, 0, 0}); }  // base layer: U(empty) is empty

    void push(const Literal& l) {
        ++(l.plus ? positive_ : negative_)[l.set];
        if (!l.plus) return;
        const bool covered = std::any_of(maximal_.begin(), maximal_.end(),
                                         [&](KSet m) { return shiftLeq(l.set, m); });
        opened_.push_back(!covered);
        if (covered) return;  // U(Pos) does not change
        Layer layer{l.set, {}, UNKNOWN, forcedTrail_.size()};
        const auto dominated = std::partition(maximal_.begin(), maximal_.end(),
                                              [&](KSet m) { return !shiftLeq(m, l.set); });
        layer.removed.assign(dominated, maximal_.end());
        maximal_.erase(dominated, maximal_.end());
        maximal_.push_back(l.set);
        if (maximal_.size() > std::size_t(MAX_ANTICHAIN))
            throw Reject("resource limit: antichain of generators too large");
        layers_.push_back(std::move(layer));
    }

    void pop(const Literal& l) {
        auto& counts = l.plus ? positive_ : negative_;
        const auto it = counts.find(l.set);
        if (it == counts.end()) throw Reject("internal error: literal stack");
        if (--it->second == 0) counts.erase(it);
        if (!l.plus) return;
        const bool opened = opened_.back();
        opened_.pop_back();
        if (!opened) return;
        const Layer& layer = layers_.back();
        // Restore the antichain (as a set; its order does not matter).
        const auto added = std::find(maximal_.begin(), maximal_.end(), layer.added);
        if (added == maximal_.end()) throw Reject("internal error: antichain undo");
        maximal_.erase(added);
        maximal_.insert(maximal_.end(), layer.removed.begin(), layer.removed.end());
        // Forget everything that was verified while this layer existed.
        while (forcedTrail_.size() > layer.forcedMark) {
            forced_.erase(forcedTrail_.back());
            forcedTrail_.pop_back();
        }
        layers_.pop_back();
    }

    bool isPositive(KSet s) const { return positive_.count(s) != 0; }
    bool isNegative(KSet s) const { return negative_.count(s) != 0; }
    const std::vector<KSet>& maximal() const { return maximal_; }
    u64& sizeSlot() { return layers_.back().size; }  // |U(Pos)| or UNKNOWN

    bool knownForced(KSet e) const { return forced_.count(e) != 0; }
    // Call only after |U(Pos + {e})| >= t has been verified for the CURRENT Pos.
    void rememberForced(KSet e) {
        if (forced_.size() >= MAX_CACHE) return;  // not remembering is always safe
        if (forced_.insert(e).second) forcedTrail_.push_back(e);
    }

private:
    struct Layer {
        KSet added;                 // the literal that opened the layer
        std::vector<KSet> removed;  // former maximal members below it
        u64 size;                   // |U(Pos)|, filled in on demand
        std::size_t forcedMark;     // forcedTrail_ size when the layer opened
    };
    std::unordered_map<KSet, std::uint32_t> positive_, negative_;  // multiplicity
    std::vector<KSet> maximal_;
    std::vector<Layer> layers_;
    std::vector<bool> opened_;  // per positive literal: did it open a layer?
    std::unordered_set<KSet> forced_;
    std::vector<KSet> forcedTrail_;  // members of forced_ in order of insertion
};

class FileChecker {
public:
    FileChecker(const Params& p, UCounter& counter, LineReader& reader, PathTrie& trie, FileResult& result)
        : p_(p), counter_(counter), reader_(reader), trie_(trie), result_(result) {}

    // Returns normally only if the whole file is valid; otherwise throws Reject
    // and line() is the offending line.
    void check() {
        header();
        pathLines();
        tree();
        expectWord("END");
        ++line_;
        std::string_view extra;
        if (reader_.next(extra)) throw Reject("trailing data after END");
    }
    u64 line() const { return line_; }

private:
    static constexpr int MAX_TOKENS = MAX_N + 2;

    // Reads the next line and splits it at single spaces.  The tokens point
    // into the reader's buffer and are valid until the next call.
    void next(const char* expected) {
        ++line_;
        std::string_view s;
        if (!reader_.next(s)) {
            if (line_ == 1) throw Reject("empty file");
            throw Reject(std::string("unexpected end of file, expected ") + expected);
        }
        ntok_ = 0;
        std::size_t start = 0;
        for (std::size_t i = 0; i <= s.size(); ++i) {
            if (i < s.size() && s[i] != ' ') continue;
            if (i == start) throw Reject("blank line or bad spacing");
            if (ntok_ == MAX_TOKENS) throw Reject("too many tokens on a line");
            tok_[ntok_++] = s.substr(start, i - start);
            start = i + 1;
        }
    }

    void needTokens(int count) {
        if (ntok_ != count)
            throw Reject("wrong number of tokens for '" + clean(tok_[0], 20) + "': got " +
                         std::to_string(ntok_) + ", need " + std::to_string(count));
    }

    void expectWord(const char* word) {
        next(word);
        if (ntok_ != 1 || tok_[0] != word) throw Reject(std::string("expected the line ") + word);
    }

    // The k tokens starting at token `first` (token count already checked).
    KSet parseSet(int first) {
        KSet s = 0;
        u64 previous = 0;
        for (int i = 0; i < p_.k; ++i) {
            u64 e;
            if (!parseU64(tok_[first + i], 1, u64(p_.n), e))
                throw Reject("set element is not an integer in 1..n: '" + clean(tok_[first + i], 40) + "'");
            if (e <= previous) throw Reject("set elements are not strictly increasing");
            previous = e;
            s |= u64{1} << (e - 1);
        }
        return s;
    }

    void header() {
        next("header");
        needTokens(5);
        if (tok_[0] != "MMSCERT") throw Reject("bad magic word in header");
        if (tok_[1] != "1") throw Reject("unsupported certificate version");
        const u64 expected[3] = {u64(p_.n), u64(p_.k), p_.t};
        const char* const name[3] = {"n", "k", "t"};
        for (int i = 0; i < 3; ++i) {
            u64 v;
            if (!parseU64(tok_[2 + i], 0, UINT64_MAX, v))
                throw Reject(std::string("header ") + name[i] + " is not a valid integer");
            if (v != expected[i])
                throw Reject(std::string("header mismatch: ") + name[i] + " = " + std::to_string(v) +
                             ", expected " + std::to_string(expected[i]));
        }
    }

    void pathLines() {
        std::vector<Literal> path;
        for (;;) {
            next("P line or BEGIN");
            if (ntok_ == 1 && tok_[0] == "BEGIN") break;
            if (tok_[0] != "P") throw Reject("expected a P line or BEGIN");
            needTokens(p_.k + 2);
            if (tok_[1] != "+" && tok_[1] != "-") throw Reject("path literal sign must be + or -");
            const Literal lit{tok_[1] == "+", parseSet(2)};
            path.push_back(lit);
            literals_.push(lit);
        }
        if (!path.empty()) {
            std::vector<PathTrie::Node> nodes;
            trie_.extend(PathTrie::ROOT, path, nodes);
            result_.path = nodes.back();
            result_.pathLength = path.size();
        }
    }

    struct Frame {  // an enclosing B node and the child we are in
        KSet set;
        bool onPlusSide;
        PathTrie::Node node;  // path down to that child, once a D leaf needed it
    };

    // The trie node of the current node's whole path (open is not empty).  If a
    // frame's node is known, so are all those below it: nodes are filled in
    // from the bottom up, and only the top frame ever changes sides.
    PathTrie::Node currentPath(std::vector<Frame>& open) {
        std::size_t known = open.size();
        while (known > 0 && open[known - 1].node == PathTrie::NONE) --known;
        if (known < open.size()) {
            std::vector<Literal> tail;
            for (std::size_t i = known; i < open.size(); ++i) tail.push_back({open[i].onPlusSide, open[i].set});
            std::vector<PathTrie::Node> nodes;
            trie_.extend(known > 0 ? open[known - 1].node : result_.path, tail, nodes);
            for (std::size_t i = known; i < open.size(); ++i) open[i].node = nodes[i - known];
        }
        return open.back().node;
    }

    // Preorder walk with an explicit stack.  literals_ always holds exactly the
    // literals (file path + enclosing B edges) of the current node.
    void tree() {
        std::vector<Frame> open;
        for (;;) {
            next("tree node");
            if (tok_[0] == "B") {
                needTokens(p_.k + 1);
                const KSet e = parseSet(1);
                ++result_.stats.branches;
                open.push_back({e, false, PathTrie::NONE});
                literals_.push({false, e});  // first child: x(E) < 0
                continue;
            }
            if (tok_[0] == "C") {
                needTokens(1);
                countLeaf();
            } else if (tok_[0] == "D") {
                needTokens(1);
                // At the root of a file's tree the D leaf's path IS the file's
                // path, so the file would be proved by itself.  Rejecting this
                // makes every D leaf point to a strictly longer path.
                if (open.empty())
                    throw Reject("the whole tree of this file is D: it would be proved by itself");
                ++result_.stats.dLeaves;
                result_.delegations.push_back({line_, currentPath(open)});
            } else if (tok_[0] == "F") {
                needTokens(2);
                farkasLeaf();
            } else {
                throw Reject("unknown tree node '" + clean(tok_[0], 20) + "'");
            }
            // A subtree is complete: move to the next unvisited child.
            for (;;) {
                if (open.empty()) return;
                Frame& f = open.back();
                if (!f.onPlusSide) {
                    literals_.pop({false, f.set});
                    literals_.push({true, f.set});  // second child: x(E) >= 0
                    f.onPlusSide = true;
                    f.node = PathTrie::NONE;
                    break;
                }
                literals_.pop({true, f.set});
                open.pop_back();
            }
        }
    }

    u64 countU(const std::vector<KSet>& family) {
        ++result_.stats.counts;
        return counter_.count(family, p_.n, p_.k);
    }

    // |U(Pos)|, computed once per layer from its maximal members.
    u64 sizeUPos() {
        u64& size = literals_.sizeSlot();
        if (size == PathLiterals::UNKNOWN) size = countU(literals_.maximal());
        return size;
    }

    void countLeaf() {
        ++result_.stats.cLeaves;
        const u64 size = sizeUPos();
        if (size < p_.t)
            throw Reject("invalid C leaf: |U(Pos)| = " + std::to_string(size) + " < t = " + std::to_string(p_.t));
    }

    // |U({E})|.  It depends on E only (n and k are fixed), so it is memoised.
    u64 sizeAlone(KSet e) {
        const auto hit = alone_.find(e);
        if (hit != alone_.end()) return hit->second;
        scratch_.assign(1, e);
        const u64 size = countU(scratch_);
        if (alone_.size() >= MAX_CACHE) alone_.clear();
        alone_.emplace(e, size);
        return size;
    }

    // The componentwise minimum of two k-sets (again a k-set: if a_i < a_(i+1)
    // and b_i < b_(i+1) then min(a_i, b_i) < min(a_(i+1), b_(i+1))).
    static KSet meet(KSet a, KSet b) {
        KSet r = 0;
        for (; a != 0 && b != 0; a &= a - 1, b &= b - 1)
            r |= u64{1} << std::min(__builtin_ctzll(a), __builtin_ctzll(b));
        return r;
    }

    // Is |U(Pos + {E})| >= t ?  Yes if that was verified before for a Pos that
    // this one extends (see PathLiterals).  Yes if already |U({E})| >= t.
    // Otherwise by inclusion-exclusion
    //     |U(Pos + {E})| = |U(Pos)| + |U({E})| - |U(Pos) & U({E})| ,
    // and since  T <= g and T <= E  iff  T <= meet(g, E),
    //     U(Pos) & U({E}) = U({ meet(g, E) : g maximal in Pos }) .
    // The family of meets is usually much simpler than Pos, hence faster.
    void requireForced(KSet e) {
        ++result_.stats.forced;
        if (literals_.knownForced(e)) {
            ++result_.stats.cached;
            return;
        }
        const u64 sizeE = sizeAlone(e);
        if (sizeE < p_.t) {
            const u64 sizePos = sizeUPos();
            scratch_.clear();
            for (KSet g : literals_.maximal()) scratch_.push_back(meet(g, e));
            const u64 common = countU(scratch_);
            if (common > sizeE || common > sizePos) throw Reject("internal error: intersection too large");
            const u64 size = sizePos + (sizeE - common);  // <= C(n,k): no overflow
            if (size < p_.t)
                throw Reject("N row on " + showSet(e) + " is neither a negative literal nor forced: |U(Pos+{E})| = " +
                             std::to_string(size) + " < t = " + std::to_string(p_.t));
        }
        literals_.rememberForced(e);
    }

    void addTo(i128& acc, i128 value) {
        if (__builtin_add_overflow(acc, value, &acc)) throw Reject("arithmetic overflow");
    }
    void subFrom(i128& acc, i128 value) {
        if (__builtin_sub_overflow(acc, value, &acc)) throw Reject("arithmetic overflow");
    }

    void farkasLeaf() {
        ++result_.stats.fLeaves;
        const u64 leafLine = line_;
        u64 m;
        if (!parseU64(tok_[1], 0, MAX_ROWS, m)) throw Reject("bad or too large row count");
        i128 sum[MAX_N] = {};  // weighted sum of the left-hand coefficient vectors
        bool positiveRhs = false;
        for (u64 r = 0; r < m; ++r) {
            next("F row");
            ++result_.stats.rows;
            const std::string_view kind = tok_[0];
            if (kind != "M" && kind != "S" && kind != "P" && kind != "N")
                throw Reject("unknown row type '" + clean(kind, 20) + "'");
            needTokens(kind == "M" ? 3 : kind == "S" ? 2 : p_.k + 2);
            u128 raw;
            if (!parseBelow(tok_[1], MULT_LIMIT, raw) || raw == 0)
                throw Reject("multiplier is not a positive integer below 2^100");
            const i128 mult = i128(raw);
            if (kind == "M") {  // x_i - x_{i+1} >= 0
                u64 i;
                if (p_.n < 2 || !parseU64(tok_[2], 1, u64(p_.n - 1), i))
                    throw Reject("M row index is not in 1..n-1");
                addTo(sum[i - 1], mult);
                subFrom(sum[i], mult);
            } else if (kind == "S") {  // x_1 + ... + x_n >= 0
                for (int i = 0; i < p_.n; ++i) addTo(sum[i], mult);
            } else if (kind == "P") {  // x(E) >= 0
                const KSet e = parseSet(2);
                if (!literals_.isPositive(e))
                    throw Reject("P row on " + showSet(e) + ": not a positive literal on the path");
                for (u64 x = e; x != 0; x &= x - 1) addTo(sum[__builtin_ctzll(x)], mult);
            } else {  // N:  -x(E) >= 1
                const KSet e = parseSet(2);
                if (!literals_.isNegative(e)) requireForced(e);
                for (u64 x = e; x != 0; x &= x - 1) subFrom(sum[__builtin_ctzll(x)], mult);
                positiveRhs = true;  // the right-hand side gains mult > 0
            }
        }
        const u64 lastLine = line_;
        line_ = leafLine;  // report whole-leaf failures at the F line
        if (!positiveRhs) throw Reject("invalid F leaf: right-hand side sum is not positive (no N row)");
        for (int i = 0; i < p_.n; ++i)
            if (sum[i] != 0)
                throw Reject("invalid F leaf: weighted coefficient of x_" + std::to_string(i + 1) + " is not zero");
        line_ = lastLine;
    }

    const Params& p_;
    UCounter& counter_;
    LineReader& reader_;
    PathTrie& trie_;
    FileResult& result_;
    u64 line_ = 0;
    std::string_view tok_[MAX_TOKENS];
    int ntok_ = 0;
    PathLiterals literals_;  // one per file: nothing carries over between files
    std::unordered_map<KSet, u64> alone_;
    std::vector<KSet> scratch_;
};

// The file is read exactly once: the paths used for completeness and the tree
// that is verified come from the same bytes.
static void checkFile(const fs::path& path, const Params& params, UCounter& counter, std::vector<char>& buffer,
                      PathTrie& trie, FileResult& result) {
    u64 line = 0;
    try {
        LineReader reader(buffer);
        reader.open(path);
        FileChecker checker(params, counter, reader, trie, result);
        try {
            checker.check();
        } catch (...) {
            line = checker.line();
            throw;
        }
        result.status = FileResult::OK;
    } catch (const std::exception& error) {
        result.status = FileResult::BAD;
        result.line = line;
        result.reason = error.what();
    }
}

// ===========================================================================
// 4. Completeness of the file set
// ===========================================================================
//
// Spec: exactly one file has the empty path (the root file); no two files have
// the same path; every D leaf, with full path p, has a file whose path is p;
// every other file is the target of exactly one D leaf.  In addition no D leaf
// may be proved by its own file.
//
// Why this closes the proof: a file's D leaves have paths that start with the
// file's path and are strictly longer, so following D leaves can never cycle.
// Going backwards from any file along its unique incoming D leaf shortens the
// path each time, so it must end at the only file with no incoming D leaf, the
// root: every file hangs in one tree below the root file.

struct Incomplete {
    std::size_t file;
    u64 line;
    std::string reason;
};

// Paths are PathTrie nodes: equal node <=> equal list of literals, in order.
static bool delegationsComplete(const std::vector<FileResult>& files, const std::vector<std::string>& names,
                                const PathTrie& trie, Incomplete& why) {
    const auto beginLine = [&](std::size_t f) { return files[f].pathLength + 2; };

    std::unordered_map<PathTrie::Node, std::size_t> fileAt;  // path -> file
    for (std::size_t f = 0; f < files.size(); ++f) {
        const auto [it, added] = fileAt.try_emplace(files[f].path, f);
        if (!added) {
            why = {f, beginLine(f),
                   "completeness: two files have the same path (the other one is " + clean(names[it->second]) + ")"};
            return false;
        }
    }
    const auto rootEntry = fileAt.find(PathTrie::ROOT);
    if (rootEntry == fileAt.end()) {
        why = {0, files.empty() ? 0 : beginLine(0), "completeness: there is no root file (no file has the empty path)"};
        return false;
    }
    const std::size_t root = rootEntry->second;

    std::vector<char> targeted(files.size(), 0);
    for (std::size_t f = 0; f < files.size(); ++f)
        for (const Delegation& d : files[f].delegations) {
            const auto it = fileAt.find(d.path);
            if (it == fileAt.end()) {
                why = {f, d.line, "completeness: no file has the path of this D leaf (missing file?)"};
                return false;
            }
            const std::size_t g = it->second;
            // Already guaranteed by the file checker; checked again here.
            if (g == f || trie.length(files[g].path) <= trie.length(files[f].path)) {
                why = {f, d.line, "completeness: D leaf does not lead to a strictly longer path"};
                return false;
            }
            if (targeted[g]) {
                why = {f, d.line, "completeness: a second D leaf points to " + clean(names[g])};
                return false;
            }
            targeted[g] = 1;
        }
    for (std::size_t g = 0; g < files.size(); ++g)
        if (g != root && !targeted[g]) {
            why = {g, beginLine(g), "completeness: this file is not the target of any D leaf"};
            return false;
        }
    return true;
}

// ===========================================================================
// 5. Driver
// ===========================================================================

static int usage() {
    std::fprintf(stderr,
                 "usage: check [-j N] <directory> <n> <k> <t>\n"
                 "       check --count <n> <k>\n"
                 "requires 1 <= k <= n <= %d and t >= 1\n",
                 MAX_N);
    return 2;
}

// Test hook.  stdin: any number of families "m  e..(m*k integers)".
// stdout: one line "<|U(G)|> <microseconds> <memo states>" per family.
static int countMode(int n, int k) {
    UCounter counter;
    for (;;) {
        unsigned long long m;
        const int got = std::scanf("%llu", &m);
        if (got == EOF) return std::fflush(stdout) == 0 ? 0 : 2;
        if (got != 1) return 2;
        std::vector<KSet> family;
        for (unsigned long long g = 0; g < m; ++g) {
            KSet s = 0;
            int previous = 0;
            for (int i = 0; i < k; ++i) {
                int e;
                if (std::scanf("%d", &e) != 1 || e <= previous || e > n) return 2;
                previous = e;
                s |= u64{1} << (e - 1);
            }
            family.push_back(s);
        }
        try {
            const auto start = std::chrono::steady_clock::now();
            const u64 size = counter.count(family, n, k);
            const auto stop = std::chrono::steady_clock::now();
            const long long ns = std::chrono::duration_cast<std::chrono::nanoseconds>(stop - start).count();
            std::printf("%llu %lld.%03lld %zu\n", (unsigned long long)size, ns / 1000, ns % 1000,
                        counter.lastStates());
        } catch (const std::exception& error) {
            std::fprintf(stderr, "count error: %s\n", error.what());
            return 1;
        }
    }
}

static bool parseNK(const char* a, const char* b, Params& p) {
    u64 n, k;
    if (!parseU64(a, 1, MAX_N, n) || !parseU64(b, 1, n, k)) return false;
    p.n = int(n), p.k = int(k);
    return true;
}

static int verify(const std::string& directory, const Params& params, unsigned jobs) {
    const auto start = std::chrono::steady_clock::now();

    std::vector<fs::path> paths;
    std::error_code ec;
    fs::directory_iterator it(directory, ec);
    for (; !ec && it != fs::directory_iterator(); it.increment(ec)) paths.push_back(it->path());
    if (ec) {
        std::fprintf(stderr, "error: cannot list directory: %s\n", clean(ec.message()).c_str());
        return 2;
    }
    std::sort(paths.begin(), paths.end());
    std::vector<std::string> names;
    for (const fs::path& p : paths) names.push_back(p.string());

    const auto fail = [&](std::size_t file, u64 line, const std::string& reason) {
        const std::string where = paths.empty() ? directory : names[file];
        std::fprintf(stderr, "FAILED: %s:%llu: %s\n", clean(where, 1000).c_str(), (unsigned long long)line,
                     reason.c_str());
        return 1;
    };
    if (paths.empty()) return fail(0, 0, "no certificate files in the directory");
    for (std::size_t i = 0; i < paths.size(); ++i) {
        const fs::file_status status = fs::symlink_status(paths[i], ec);
        if (ec || !fs::is_regular_file(status)) return fail(i, 0, "directory entry is not a regular file");
    }

    // Files are handed out in sorted order.  A file is skipped only if an
    // earlier one has already failed, so the failure reported (the first in
    // sorted order) does not depend on the thread schedule.
    std::vector<FileResult> results(paths.size());
    PathTrie trie;
    std::atomic<std::size_t> nextFile{0};
    std::atomic<std::size_t> firstBad{paths.size()};
    const auto work = [&]() {
        UCounter counter;
        std::vector<char> buffer;
        for (;;) {
            const std::size_t i = nextFile.fetch_add(1);
            if (i >= paths.size()) return;
            if (i > firstBad.load()) continue;
            checkFile(paths[i], params, counter, buffer, trie, results[i]);
            if (results[i].status != FileResult::OK) {
                std::size_t seen = firstBad.load();
                while (i < seen && !firstBad.compare_exchange_weak(seen, i)) {
                }
            }
        }
    };
    const std::size_t threads = std::min<std::size_t>(jobs, paths.size());
    if (threads <= 1) {
        work();
    } else {
        std::vector<std::jthread> pool;
        for (std::size_t i = 0; i < threads; ++i) pool.emplace_back(work);
    }  // jthread joins here

    for (std::size_t i = 0; i < results.size(); ++i)
        if (results[i].status == FileResult::BAD) return fail(i, results[i].line, results[i].reason);

    // Fail closed: success requires an explicit OK for every single file.
    Stats total;
    for (std::size_t i = 0; i < results.size(); ++i) {
        if (results[i].status != FileResult::OK) return fail(i, 0, "internal error: file was not checked");
        total.add(results[i].stats);
    }
    Incomplete why;
    if (!delegationsComplete(results, names, trie, why)) return fail(why.file, why.line, why.reason);

    const long long ms = std::chrono::duration_cast<std::chrono::milliseconds>(
                             std::chrono::steady_clock::now() - start).count();
    std::printf("files=%zu B=%llu C=%llu D=%llu F=%llu rows=%llu forced_checks=%llu forced_cached=%llu "
                "U_counts=%llu seconds=%lld.%03lld\n",
                results.size(), (unsigned long long)total.branches, (unsigned long long)total.cLeaves,
                (unsigned long long)total.dLeaves, (unsigned long long)total.fLeaves,
                (unsigned long long)total.rows, (unsigned long long)total.forced,
                (unsigned long long)total.cached, (unsigned long long)total.counts, ms / 1000, ms % 1000);
    std::printf("VERIFIED n=%d k=%d t=%llu\n", params.n, params.k, (unsigned long long)params.t);
    if (std::fflush(stdout) != 0 || std::ferror(stdout)) return 2;
    return 0;
}

int main(int argc, char** argv) {
    try {
        if (argc >= 2 && std::string_view(argv[1]) == "--count") {
            Params p;
            if (argc != 4 || !parseNK(argv[2], argv[3], p)) return usage();
            return countMode(p.n, p.k);
        }
        u64 jobs = 1;
        std::vector<const char*> args;
        for (int i = 1; i < argc; ++i) {
            if (std::string_view(argv[i]) == "-j") {
                if (i + 1 >= argc || !parseU64(argv[++i], 1, 1024, jobs)) return usage();
            } else {
                args.push_back(argv[i]);
            }
        }
        Params params;
        if (args.size() != 4 || !parseNK(args[1], args[2], params) || !parseU64(args[3], 1, UINT64_MAX, params.t))
            return usage();
        return verify(args[0], params, unsigned(jobs));
    } catch (const std::exception& error) {
        std::fprintf(stderr, "FAILED: %s\n", clean(error.what()).c_str());
        return 2;
    }
}
