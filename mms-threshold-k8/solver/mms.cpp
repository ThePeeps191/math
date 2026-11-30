// Branch-and-cut for "every sorted x with sum >= 0 has >= T nonnegative k-sums", with strong LP propagation,
// multi-threaded, writing a certificate set (notes/CERT_SPEC.md). The search is floating point; every pruning
// step is converted to exact integer Farkas multipliers and re-verified before it is used. A run counts as a PROOF
// only after the independent checker accepts the certificate directory.
#include <algorithm>
#include <atomic>
#include <charconv>
#include <condition_variable>
#include <deque>
#include <filesystem>
#include <fstream>
#include <mutex>
#include <set>
#include <thread>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
using std::vector;

static int n, k, M_ROWS;
static uint64_t CB[64][17];
static uint32_t N, T;
static vector<uint8_t> EL;  // N*k elements (0-based, increasing), colex order
static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static inline const uint8_t* el(uint32_t r) { return &EL[(size_t)r * k]; }
template <class F> static inline void forPred(uint32_t r, F f) {  // lower one element by 1 (a "higher-sum" neighbour)
  const uint8_t* s = el(r);
  for (int j = 0; j < k; j++) { int v = s[j]; if (j == 0 ? v > 0 : v - 1 > s[j - 1]) f(r - (uint32_t)CB[v - 1][j]); }
}
template <class F> static inline void forSucc(uint32_t r, F f) {  // raise one element by 1
  const uint8_t* s = el(r);
  for (int j = 0; j < k; j++) { int v = s[j]; if (j == k - 1 ? v + 1 < n : v + 1 < s[j + 1]) f(r + (uint32_t)CB[v][j]); }
}
static inline bool leq(uint32_t a, uint32_t b) { const uint8_t *s = el(a), *t = el(b); for (int j = 0; j < k; j++) if (s[j] > t[j]) return false; return true; }
static void initTables() {
  for (int a = 0; a < 64; a++) { CB[a][0] = 1; for (int b = 1; b <= 16; b++) CB[a][b] = a ? CB[a - 1][b - 1] + CB[a - 1][b] : 0; }
  N = (uint32_t)CB[n][k];
  EL.resize((size_t)N * k);
  vector<int> c(k); for (int j = 0; j < k; j++) c[j] = j;
  for (uint32_t r = 0; r < N; r++) {
    for (int j = 0; j < k; j++) EL[(size_t)r * k + j] = c[j];
    int j = 0; while (j < k - 1 && c[j] + 1 == c[j + 1]) j++;
    c[j]++; for (int i = 0; i < j; i++) c[i] = i;
  }
}

// ---------------- zeta transforms on the shift lattice, k passes of contiguous vector adds ----------------
static inline void vadd(uint32_t* __restrict d, const uint32_t* __restrict s, size_t m) { for (size_t i = 0; i < m; i++) d[i] += s[i]; }
// F[S] <- sum_{T <= S componentwise} F[T].  Coordinates processed from the last to the first.
static void downPass(uint32_t* F, int j, int level, uint64_t base, int ub) {
  if (level == j) {
    if (j == 0) { for (int v = 1; v < ub; v++) F[base + v] += F[base + v - 1]; return; }
    for (int v = j + 1; v < ub; v++) vadd(F + base + CB[v][j + 1], F + base + CB[v - 1][j + 1], CB[v - 1][j]);
    return;
  }
  for (int v = level; v < ub; v++) downPass(F, j, level - 1, base + CB[v][level + 1], v);
}
static void downSum(uint32_t* F) { for (int j = k - 1; j >= 0; j--) downPass(F, j, k - 1, 0, n); }
// F[S] <- sum_{T >= S componentwise} F[T].  Coordinates processed from the first to the last.
static void upPass(uint32_t* F, int j, int level, uint64_t base, int ub) {
  if (level == j) {
    if (j == 0) { for (int v = ub - 2; v >= 0; v--) F[base + v] += F[base + v + 1]; return; }
    for (int v = ub - 2; v >= j; v--) vadd(F + base + CB[v][j + 1], F + base + CB[v + 1][j + 1], CB[v][j]);
    return;
  }
  for (int v = level; v < ub; v++) upPass(F, j, level - 1, base + CB[v][level + 1], v);
}
static void upSum(uint32_t* F) { for (int j = 0; j < k; j++) upPass(F, j, k - 1, 0, n); }

// ---------------- LP: phase-1 revised simplex on the Farkas system ----------------
// find lambda >= 0 with sum lambda_c a_c = 0 (rows 0..n-1) and sum over N-columns lambda = 1 (row n).
// Feasible  <=> the primal {x sorted, sum>=0, x(P)>=0, x(Q)<=-1} is infeasible.
enum : uint8_t { ART = 0, MONO = 1, SUMC = 2, POS = 3, NEG = 4 };
struct Col { uint8_t type; uint32_t id; };
static thread_local long long nPivot = 0, nLP = 0, nLPfail = 0;
static int WANT = 8; static double OBJEPS = 1e-9; static size_t WMAX = 1536;
struct LP {
  int m = 0;
  vector<double> B, xb, y;
  vector<Col> basis;
  void init() {
    m = n + 1; B.assign((size_t)m * m, 0); xb.assign(m, 0); y.assign(m, 1.0); basis.assign(m, {ART, 0});
    for (int i = 0; i < m; i++) B[(size_t)i * m + i] = 1;
    for (int i = 0; i < n; i++) xb[i] = 1e-10 * (1 + ((i * 7919) % 101));
    xb[n] = 1.0;
  }
  double objective() const { double o = 0; for (int i = 0; i < m; i++) if (basis[i].type == ART) o += xb[i]; return o; }
  inline double dot(const Col& c) const {  // y . a_c
    switch (c.type) {
      case MONO: return y[c.id] - y[c.id + 1];
      case SUMC: { double v = 0; for (int i = 0; i < n; i++) v += y[i]; return v; }
      case POS: { const uint8_t* s = el(c.id); double v = 0; for (int j = 0; j < k; j++) v += y[s[j]]; return v; }
      case NEG: { const uint8_t* s = el(c.id); double v = y[n]; for (int j = 0; j < k; j++) v -= y[s[j]]; return v; }
    }
    return 0;
  }
  void column(const Col& c, double* d) const {  // d = B * a_c   (B holds the basis inverse)
    for (int i = 0; i < m; i++) {
      const double* row = &B[(size_t)i * m]; double v = 0;
      switch (c.type) {
        case MONO: v = row[c.id] - row[c.id + 1]; break;
        case SUMC: for (int t = 0; t < n; t++) v += row[t]; break;
        case POS: { const uint8_t* s = el(c.id); for (int j = 0; j < k; j++) v += row[s[j]]; } break;
        case NEG: { const uint8_t* s = el(c.id); v = row[n]; for (int j = 0; j < k; j++) v -= row[s[j]]; } break;
      }
      d[i] = v;
    }
  }
  void pivot(int leave, const Col& enter, const double* d, double dotEnter) {
    double piv = d[leave]; double* lr = &B[(size_t)leave * m];
    double inv = 1.0 / piv;
    for (int j = 0; j < m; j++) lr[j] *= inv;
    xb[leave] *= inv;
    for (int i = 0; i < m; i++) {
      if (i == leave) continue; double f = d[i]; if (fabs(f) < 1e-13) continue;
      double* row = &B[(size_t)i * m]; for (int j = 0; j < m; j++) row[j] -= f * lr[j];
      xb[i] -= f * xb[leave]; if (xb[i] < 0 && xb[i] > -1e-9) xb[i] = 0;
    }
    // y' = y + reducedCost(enter) * (new leaving row), reducedCost = -y.a
    for (int j = 0; j < m; j++) y[j] -= dotEnter * lr[j];
    basis[leave] = enter; nPivot++;
  }
  void recomputeY() { for (int j = 0; j < m; j++) y[j] = 0; for (int i = 0; i < m; i++) if (basis[i].type == ART) { const double* row = &B[(size_t)i * m]; for (int j = 0; j < m; j++) y[j] += row[j]; } }
  // cols: candidate columns. cand: partial-pricing list (kept by caller). returns 1 feasible(primal), 0 infeasible, -1 trouble
  int solve(const vector<Col>& cols, const Col* extra) {
    nLP++;
    double d[72];
    int it = 0, itmax = 40 * m + 2000; bool bland = false;
    static thread_local vector<uint32_t> cand; cand.clear();
    static thread_local size_t cursor = 0;
    size_t nc = cols.size(); if (cursor >= nc) cursor = 0;
    int sinceRefresh = 0;
    while (true) {
      if (objective() <= OBJEPS) return 0;
      Col enter{ART, 0}; double best = 1e-9;
      if (extra) { double v = dot(*extra); if (v > best) { best = v; enter = *extra; } }
      {  // short list first
        size_t w = 0;
        for (size_t t = 0; t < cand.size(); t++) { double v = dot(cols[cand[t]]); if (v > 1e-9) { cand[w++] = cand[t]; if (v > best) { best = v; enter = cols[cand[t]]; } } }
        cand.resize(w);
      }
      if (enter.type == ART) {  // cyclic partial pricing: scan on from the cursor until WANT improving columns are found
        cand.clear();
        size_t c = cursor, scanned = 0;
        while (scanned < nc) {
          double v = dot(cols[c]);
          if (v > 1e-9) { cand.push_back((uint32_t)c); if (v > best) { best = v; enter = cols[c]; } if ((int)cand.size() >= WANT || bland) { scanned++; if (++c == nc) c = 0; break; } }
          scanned++; if (++c == nc) c = 0;
        }
        cursor = c;
      }
      if (enter.type == ART) {   // optimal as far as the running y says; confirm once with a fresh y if it may have drifted
        if (sinceRefresh > 12) { recomputeY(); sinceRefresh = 0; continue; }
        return objective() > 1e-7 ? 1 : 0;   // must exceed the total perturbation of the right-hand side
      }
      double dotE = dot(enter);
      column(enter, d);
      int leave = -1; double bt = 1e300, bp = 0;
      for (int i = 0; i < m; i++) if (d[i] > 1e-9) { double t = (xb[i] > 0 ? xb[i] : 0) / d[i]; if (t < bt - 1e-12 || (t < bt + 1e-12 && d[i] > bp)) { bt = t; leave = i; bp = d[i]; } }
      if (leave < 0) { nLPfail++; return -1; }
      pivot(leave, enter, d, dotE); sinceRefresh++;
      if (++it % 64 == 0) { recomputeY(); sinceRefresh = 0; }
      if (it > itmax / 2) bland = true;
      if (it > 4 * itmax) { nLPfail++; return -1; }
    }
  }
  void point(double* x) const { double p = y[n]; for (int i = 0; i < n; i++) x[i] = -y[i] / p; }
};
static inline double val(const double* x, uint32_t r) { const uint8_t* s = el(r); double v = 0; for (int j = 0; j < k; j++) v += x[s[j]]; return v; }

// ---------------- search state ----------------
struct Bits {
  vector<uint64_t> w;
  void init() { w.assign((N + 63) / 64, 0); }
  inline bool get(uint32_t r) const { return (w[r >> 6] >> (r & 63)) & 1; }
  inline void set(uint32_t r) { w[r >> 6] |= 1ULL << (r & 63); }
};
struct Node {
  Bits P, Mn;                   // positive (down-closed) and negative (up-closed) families
  uint32_t cntP = 0, cntM = 0;
  vector<uint32_t> Pg, Mg;      // generators
  vector<uint32_t> lo, hi;      // minimal / maximal undecided candidates (may contain stale entries)
  LP lp;
  bool conflict = false;
};
static thread_local vector<uint32_t> stk;
static inline bool allPredIn(const Node& s, uint32_t u) { bool ok = true; forPred(u, [&](uint32_t q) { ok &= s.P.get(q); }); return ok; }
static inline bool allSuccIn(const Node& s, uint32_t u) { bool ok = true; forSucc(u, [&](uint32_t q) { ok &= s.Mn.get(q); }); return ok; }
static void addPos(Node& s, uint32_t g) {
  if (s.P.get(g)) return;
  s.Pg.push_back(g);
  stk.clear(); stk.push_back(g); s.P.set(g); s.cntP++;
  static thread_local vector<uint32_t> added; added.clear(); added.push_back(g);
  while (!stk.empty()) { uint32_t r = stk.back(); stk.pop_back(); if (s.Mn.get(r)) s.conflict = true;
    forPred(r, [&](uint32_t q) { if (!s.P.get(q)) { s.P.set(q); s.cntP++; stk.push_back(q); added.push_back(q); } }); }
  for (uint32_t r : added) forSucc(r, [&](uint32_t q) { if (!s.P.get(q) && !s.Mn.get(q) && allPredIn(s, q)) s.lo.push_back(q); });
}
static void addNeg(Node& s, uint32_t g) {
  if (s.Mn.get(g)) return;
  s.Mg.push_back(g);
  stk.clear(); stk.push_back(g); s.Mn.set(g); s.cntM++;
  static thread_local vector<uint32_t> added; added.clear(); added.push_back(g);
  while (!stk.empty()) { uint32_t r = stk.back(); stk.pop_back(); if (s.P.get(r)) s.conflict = true;
    forSucc(r, [&](uint32_t q) { if (!s.Mn.get(q)) { s.Mn.set(q); s.cntM++; stk.push_back(q); added.push_back(q); } }); }
  for (uint32_t r : added) forPred(r, [&](uint32_t q) { if (!s.P.get(q) && !s.Mn.get(q) && allSuccIn(s, q)) s.hi.push_back(q); });
}
static void pruneGens(Node& s) {
  size_t w = 0;
  for (uint32_t g : s.Pg) { bool maximal = true; forSucc(g, [&](uint32_t q) { if (s.P.get(q)) maximal = false; }); if (maximal) s.Pg[w++] = g; }
  s.Pg.resize(w); w = 0;
  for (uint32_t g : s.Mg) { bool minimal = true; forPred(g, [&](uint32_t q) { if (s.Mn.get(q)) minimal = false; }); if (minimal) s.Mg[w++] = g; }
  s.Mg.resize(w);
}
static void cleanCands(const Node& s, vector<uint32_t>& v) {
  std::sort(v.begin(), v.end()); v.erase(std::unique(v.begin(), v.end()), v.end());
  size_t w = 0; for (uint32_t r : v) if (!s.P.get(r) && !s.Mn.get(r)) v[w++] = r; v.resize(w);
}

static thread_local vector<uint32_t> LS, RS;
static thread_local double tSum = 0, tLPt = 0;
static void computeL(const Node& s) {
  double t0 = now();
  for (uint32_t r = 0; r < N; r++) LS[r] = !s.P.get(r);
  downSum(LS.data());
  tSum += now() - t0;
}
static void forceNegatives(Node& s) {  // S with |P u down(S)| >= T must be negative
  uint32_t need = T - s.cntP;
  for (uint32_t r = 0; r < N; r++) if (LS[r] >= need && !s.Mn.get(r)) addNeg(s, r);
}
static void buildCols(const Node& s, vector<Col>& cols) {
  cols.clear();
  for (int i = 0; i + 1 < n; i++) cols.push_back({MONO, (uint32_t)i});
  cols.push_back({SUMC, 0});
  for (uint32_t g : s.Pg) cols.push_back({POS, g});
  for (uint32_t g : s.Mg) cols.push_back({NEG, g});
}

// witness pool: points feasible for some earlier constraint system; revalidated per node
struct Witness { vector<double> x; };
static bool validFor(const Node& s, const double* x) {
  for (int i = 0; i + 1 < n; i++) if (x[i] < x[i + 1] - 1e-7) return false;
  double sm = 0; for (int i = 0; i < n; i++) sm += x[i]; if (sm < -1e-7) return false;
  for (uint32_t g : s.Pg) if (val(x, g) < -1e-7) return false;
  for (uint32_t g : s.Mg) if (val(x, g) > -1 + 1e-7) return false;
  return true;
}

// ---------------------------------------------------------------- exact certificates
struct Row { uint8_t type; uint32_t id; __int128 mult; };
static std::atomic<long long> certOK{0}, certFail{0}, certBareiss{0};
static void colVec(const Col& c, int* a) {           // a[0..n-1] = coefficient vector, a[n] = right-hand side
  for (int i = 0; i <= n; i++) a[i] = 0;
  if (c.type == MONO) { a[c.id] = 1; a[c.id + 1] = -1; }
  else if (c.type == SUMC) { for (int i = 0; i < n; i++) a[i] = 1; }
  else { const uint8_t* s = el(c.id); int sg = c.type == POS ? 1 : -1; for (int j = 0; j < k; j++) a[s[j]] = sg; if (c.type == NEG) a[n] = 1; }
}
static bool verifyMult(const vector<Col>& S, const vector<__int128>& mu) {
  __int128 acc[72]; for (int i = 0; i <= n; i++) acc[i] = 0; int a[72];
  const __int128 LIM = (__int128)1 << 99;
  for (size_t c = 0; c < S.size(); c++) { if (mu[c] < 0 || mu[c] >= LIM) return false; colVec(S[c], a); for (int i = 0; i <= n; i++) acc[i] += mu[c] * a[i]; }
  for (int i = 0; i < n; i++) if (acc[i] != 0) return false;
  return acc[n] > 0;
}
static __int128 gcd128(__int128 a, __int128 b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { __int128 t = a % b; a = b; b = t; } return a; }
// exact fallback: fraction-free Gauss-Jordan on the columns S (must be independent); fails on overflow
static bool bareiss(const vector<Col>& S, vector<__int128>& mu) {
  int m = n + 1, s = (int)S.size(); if (s > m) return false;
  vector<__int128> A((size_t)m * (s + 1), 0); int a[72];
  for (int c = 0; c < s; c++) { colVec(S[c], a); for (int r = 0; r < m; r++) A[(size_t)r * (s + 1) + c] = a[r]; }
  A[(size_t)n * (s + 1) + s] = 1;
  __int128 prev = 1;
  for (int c = 0; c < s; c++) {
    int p = -1; for (int r = c; r < m; r++) { __int128 v = A[(size_t)r * (s + 1) + c]; if (v != 0) { if (p < 0) p = r; else { __int128 w = A[(size_t)p * (s + 1) + c]; if ((v < 0 ? -v : v) < (w < 0 ? -w : w)) p = r; } } }
    if (p < 0) return false;
    if (p != c) for (int j = 0; j <= s; j++) std::swap(A[(size_t)p * (s + 1) + j], A[(size_t)c * (s + 1) + j]);
    __int128 pv = A[(size_t)c * (s + 1) + c];
    for (int r = 0; r < m; r++) {
      if (r == c) continue; __int128 f = A[(size_t)r * (s + 1) + c];
      for (int j = 0; j <= s; j++) {
        __int128 x, y, z;
        if (__builtin_mul_overflow(pv, A[(size_t)r * (s + 1) + j], &x)) return false;
        if (__builtin_mul_overflow(f, A[(size_t)c * (s + 1) + j], &y)) return false;
        if (__builtin_sub_overflow(x, y, &z)) return false;
        A[(size_t)r * (s + 1) + j] = z / prev;
      }
    }
    prev = pv;
  }
  for (int r = s; r < m; r++) if (A[(size_t)r * (s + 1) + s] != 0) return false;
  mu.assign(s, 0); __int128 sg = prev < 0 ? -1 : 1;
  for (int c = 0; c < s; c++) mu[c] = sg * A[(size_t)c * (s + 1) + s];
  return true;
}
static bool certifySupport(const vector<Col>& S, vector<__int128>& mu) {
  int m = n + 1, s = (int)S.size(); if (s == 0 || s > m) return false;
  double A[72][74]; int a[72];
  for (int c = 0; c < s; c++) { colVec(S[c], a); for (int r = 0; r < m; r++) A[r][c] = a[r]; }
  for (int r = 0; r < m; r++) A[r][s] = r == n ? 1.0 : 0.0;
  double det = 1;
  for (int c = 0; c < s; c++) {
    int p = c; for (int r = c + 1; r < m; r++) if (fabs(A[r][c]) > fabs(A[p][c])) p = r;
    if (fabs(A[p][c]) < 1e-9) return false;
    if (p != c) for (int j = 0; j <= s; j++) std::swap(A[p][j], A[c][j]);
    det *= A[c][c]; double inv = 1.0 / A[c][c];
    for (int r = c + 1; r < m; r++) { double f = A[r][c] * inv; if (f == 0) continue; for (int j = c; j <= s; j++) A[r][j] -= f * A[c][j]; }
  }
  double lam[72];
  for (int c = s - 1; c >= 0; c--) { double v = A[c][s]; for (int j = c + 1; j < s; j++) v -= A[c][j] * lam[j]; lam[c] = v / A[c][c]; if (lam[c] < -1e-7) return false; }
  det = fabs(det);
  if (det < 1e12 && det > 0.5) {
    double D = std::round(det); mu.assign(s, 0);
    for (int c = 0; c < s; c++) mu[c] = (__int128)llround(lam[c] * D);
    for (int c = 0; c < s; c++) if (mu[c] < 0) mu[c] = 0;
    if (verifyMult(S, mu)) return true;
  }
  if (bareiss(S, mu)) { certBareiss++; if (verifyMult(S, mu)) return true; }
  return false;
}
// extract an exact certificate from an LP state whose floating objective is ~0
static bool certify(const LP& lp, std::string& out) {
  for (double tol : {1e-7, 1e-9, 1e-12}) {
    vector<Col> S; for (int i = 0; i < lp.m; i++) if (lp.basis[i].type != ART && lp.xb[i] > tol) S.push_back(lp.basis[i]);
    vector<__int128> mu;
    if (!certifySupport(S, mu)) continue;
    __int128 g = 0; for (auto v : mu) g = gcd128(g, v); if (g > 1) for (auto& v : mu) v /= g;
    int cnt = 0; for (auto v : mu) cnt += v != 0;
    out += "F "; out += std::to_string(cnt); out += '\n';
    for (size_t c = 0; c < S.size(); c++) {
      if (mu[c] == 0) continue;
      char buf[48]; int len = 0; __int128 v = mu[c]; while (v) { buf[len++] = char('0' + (int)(v % 10)); v /= 10; }
      static const char* TY = "?MSPN"; out += TY[S[c].type]; out += ' '; while (len) out += buf[--len];
      if (S[c].type == MONO) { out += ' '; out += std::to_string(S[c].id + 1); }
      else if (S[c].type != SUMC) { const uint8_t* e = el(S[c].id); for (int j = 0; j < k; j++) { out += ' '; char t[4]; auto r = std::to_chars(t, t + 4, e[j] + 1); out.append(t, r.ptr); } }
      out += '\n';
    }
    certOK++; return true;
  }
  certFail++; return false;
}
static void emitSet(std::string& out, uint32_t r) { const uint8_t* e = el(r); for (int j = 0; j < k; j++) { out += ' '; out += std::to_string(e[j] + 1); } }

// ---------------------------------------------------------------- tasks
struct Lit { bool pos; uint32_t set; };
struct Task { vector<Lit> path; int bdepth = 0; };
static std::mutex qmu; static std::condition_variable qcv; static std::deque<Task> queueT; static int active = 0; static bool stopAll = false;
static std::atomic<long long> gNodes{0}, gLeafLP{0}, gLeafCount{0}, gPropPos{0}, gPropNeg{0}, gTests{0}, gTasksDone{0}, gBytes{0}, gDelegated{0};
static std::mutex fracMu; static double gFrac = 0;
static int NTHREADS = 1; static size_t FILE_LIMIT = 24u << 20; static std::string certDir, stateDir; static bool WRITE = true;
static std::string pathText(const vector<Lit>& p) { std::string s; for (auto& l : p) { s += "P "; s += l.pos ? '+' : '-'; emitSet(s, l.set); s += '\n'; } return s; }
static std::string taskName(const vector<Lit>& p) {
  if (p.empty()) return "root";
  uint64_t h = 1469598103934665603ULL, h2 = 0x9e3779b97f4a7c15ULL;
  for (auto& l : p) { uint64_t v = ((uint64_t)l.set << 1) | l.pos; h = (h ^ v) * 1099511628211ULL; h2 = (h2 + v) * 0xff51afd7ed558ccdULL; h2 ^= h2 >> 29; }
  char b[64]; snprintf(b, sizeof b, "t_%016llx%08llx", (unsigned long long)h, (unsigned long long)(h2 & 0xffffffffULL)); return b;
}
struct Worker {
  std::string out; std::string todo; size_t flushed = 0; std::ofstream f; vector<Lit> path;
  long long tests = 0;
  void flushMaybe() { if (WRITE && out.size() > (1u << 20)) { f.write(out.data(), out.size()); flushed += out.size(); out.clear(); } else if (!WRITE) { flushed += out.size(); out.clear(); } }
  size_t size() const { return flushed + out.size(); }
};

static int PROP = 1;
static bool failHard(const char* why) { printf("FATAL: %s\n", why); fflush(stdout); std::_Exit(4); }

// returns true if the node is closed (its certificate has been appended); otherwise sets branch
static bool processNode(Node& s, uint32_t& branch, Worker& W, vector<std::string>& pending) {
  vector<Col> cols;
  vector<vector<double>> wit;
  double x[72];
  bool dirtyP = true;
  while (true) {
    if (s.cntP >= T) { W.out += "C\n"; gLeafCount++; return true; }
    if (dirtyP) { computeL(s); forceNegatives(s); dirtyP = false; }
    pruneGens(s);
    buildCols(s, cols);
    int res = s.lp.solve(cols, nullptr);
    if (res == 0) {
      if (certify(s.lp, W.out)) { gLeafLP++; return true; }
      s.lp.init(); res = s.lp.solve(cols, nullptr);              // retry from a fresh basis
      if (res == 0 && certify(s.lp, W.out)) { gLeafLP++; return true; }
      if (res != 1) { s.lp.init(); break; }                       // cannot certify: branch further instead
    }
    bool haveX = res == 1;
    if (res < 0) s.lp.init();
    { size_t w = 0; for (size_t i = 0; i < wit.size(); i++) if (validFor(s, wit[i].data())) { if (w != i) wit[w].swap(wit[i]); w++; } wit.resize(w); }
    if (haveX) {
      s.lp.point(x); wit.emplace_back(x, x + n);
      uint32_t c = 0; for (uint32_t r = 0; r < N && c < T; r++) c += val(x, r) >= -1e-9;
      if (c < T) { printf("COUNTEREXAMPLE CANDIDATE count=%u T=%u x=", c, T); for (int i = 0; i < n; i++) printf("%.9g ", x[i]); printf("\n"); fflush(stdout); std::_Exit(2); }
    }
    if (!PROP || !haveX) break;
    cleanCands(s, s.lo); cleanCands(s, s.hi);
    LP base = s.lp, good, trial;
    int found = 0; bool closedNow = false, addedPos = false;
    auto test = [&](uint32_t a, bool positive) -> int {
      for (size_t i = wit.size(); i-- > 0;) { double v = val(wit[i].data(), a); if (positive ? v <= -1 + 1e-7 : v >= -1e-7) return 0; }
      W.tests++;
      trial = base; Col ex{positive ? NEG : POS, a};
      int r = trial.solve(cols, &ex);
      if (r == 0) return 1;
      if (r == 1) { double z[72]; trial.point(z); if (positive ? val(z, a) <= -1 + 1e-6 : val(z, a) >= -1e-6) wit.emplace_back(z, z + n); if (wit.size() > WMAX) wit.erase(wit.begin(), wit.begin() + WMAX / 3); }
      return 0;
    };
    // climb from a forced set to a strongest forced set, so one certificate covers everything it implies;
    // each deduction is certified exactly, written, and added to the constraints immediately
    auto probe = [&](uint32_t a, bool positive) {
      if (closedNow || s.P.get(a) || s.Mn.get(a)) return;
      if (!test(a, positive)) return;
      good = trial;
      uint32_t cur = a;
      for (int j = 0; j < k; j++) {
        int step = 1;
        while (step >= 1) {
          const uint8_t* e = el(cur); int v = e[j], w = positive ? v + step : v - step;
          bool ok = positive ? (j == k - 1 ? w < n : w < e[j + 1]) : (j == 0 ? w >= 0 : w > e[j - 1]);
          if (ok) {
            uint32_t nxt = positive ? cur + (uint32_t)(CB[w][j + 1] - CB[v][j + 1]) : cur - (uint32_t)(CB[v][j + 1] - CB[w][j + 1]);
            ok = !s.P.get(nxt) && !s.Mn.get(nxt) && test(nxt, positive);
            if (ok) { good = trial; cur = nxt; step *= 2; continue; }
          }
          step /= 2;
        }
      }
      std::string leaf;
      if (!certify(good, leaf)) return;
      W.out += "B"; emitSet(W.out, cur); W.out += '\n';
      found++;
      if (positive) { W.out += leaf; W.path.push_back({true, cur}); addPos(s, cur); gPropPos++; addedPos = true; cols.push_back({POS, cur}); }
      else { pending.push_back(leaf); W.path.push_back({false, cur}); addNeg(s, cur); gPropNeg++; cols.push_back({NEG, cur}); }
      { size_t w = 0; for (size_t i = 0; i < wit.size(); i++) { double v = val(wit[i].data(), cur); if (positive ? v >= -1e-7 : v <= -1 + 1e-7) { if (w != i) wit[w].swap(wit[i]); w++; } } wit.resize(w); }
      if (s.cntP >= T) { closedNow = true; return; }
      int r = base.solve(cols, nullptr);                          // re-optimise the warm-start basis
      if (r == 0) { std::string l2; if (certify(base, l2)) { W.out += l2; gLeafLP++; closedNow = true; s.lp = base; found = -1; } else base.init(); }
      else if (r == 1) { double z[72]; base.point(z); wit.emplace_back(z, z + n); }
      else base.init();
      W.flushMaybe();
    };
    { vector<uint32_t> lo = s.lo; for (uint32_t a : lo) probe(a, true); }
    if (!closedNow && found == 0) { vector<uint32_t> hi = s.hi; for (uint32_t a : hi) probe(a, false); }
    if (closedNow) { if (found >= 0) { W.out += "C\n"; gLeafCount++; } return true; }
    if (found == 0) break;
    s.lp = base;
    dirtyP = addedPos;
  }
  // branching: product rule on the numbers of sets decided by each side
  if (dirtyP) computeL(s);
  for (uint32_t r = 0; r < N; r++) RS[r] = !s.Mn.get(r);
  upSum(RS.data());
  double best = -1; uint32_t arg = 0; bool any = false;
  for (uint32_t r = 0; r < N; r++) if (!s.P.get(r) && !s.Mn.get(r)) { double sc = (LS[r] + 1.0) * (RS[r] + 1.0); if (sc > best) { best = sc; arg = r; any = true; } }
  if (!any) failHard("all sets decided but the node is not closed: possible counterexample or numerical failure");
  branch = arg; return false;
}

static void dfs(Node& s, int bdepth, Worker& W) {
  gNodes++;
  size_t mark = W.path.size();
  vector<std::string> pending;
  uint32_t br = 0;
  if (processNode(s, br, W, pending)) {
    std::lock_guard<std::mutex> g(fracMu); gFrac += ldexp(1.0, -bdepth);
  } else {
    W.out += "B"; emitSet(W.out, br); W.out += '\n';
    bool delegate = false;
    if (WRITE || NTHREADS > 1) {
      std::lock_guard<std::mutex> g(qmu);
      delegate = (NTHREADS > 1 && (int)queueT.size() < 2 * NTHREADS) || W.size() > FILE_LIMIT;
    }
    {
      Node c = s; addNeg(c, br); W.path.push_back({false, br}); dfs(c, bdepth + 1, W); W.path.pop_back();
    }
    if (delegate) {
      W.out += "D\n"; Task t; t.path = W.path; t.path.push_back({true, br}); t.bdepth = bdepth + 1;
      W.todo += std::to_string(t.bdepth) + " " + std::to_string(t.path.size()) + "\n" + pathText(t.path);
      { std::lock_guard<std::mutex> g(qmu); queueT.push_back(std::move(t)); }
      qcv.notify_one(); gDelegated++;
    } else { W.path.push_back({true, br}); addPos(s, br); dfs(s, bdepth + 1, W); W.path.pop_back(); }
  }
  for (size_t i = pending.size(); i-- > 0;) W.out += pending[i];
  W.path.resize(mark);
  W.flushMaybe();
}

static void runTask(const Task& t) {
  Worker W; W.path = t.path;
  std::string name = taskName(t.path), tmp = stateDir + "/" + name + ".tmp";
  if (WRITE) { W.f.open(tmp, std::ios::binary | std::ios::trunc); if (!W.f) failHard("cannot open output file"); }
  W.out = "MMSCERT 1 " + std::to_string(n) + " " + std::to_string(k) + " " + std::to_string(T) + "\n" + pathText(t.path) + "BEGIN\n";
  Node s; s.P.init(); s.Mn.init(); s.lo.push_back(0); s.hi.push_back(N - 1); s.lp.init();
  for (auto& l : t.path) { if (l.pos) addPos(s, l.set); else addNeg(s, l.set); }
  if (!t.path.empty()) {   // rebuild candidate lists for the replayed node
    s.lo.clear(); s.hi.clear();
    for (uint32_t r = 0; r < N; r++) if (!s.P.get(r) && !s.Mn.get(r)) { if (allPredIn(s, r)) s.lo.push_back(r); if (allSuccIn(s, r)) s.hi.push_back(r); }
  }
  dfs(s, t.bdepth, W);
  W.out += "END\n";
  if (WRITE) {
    W.f.write(W.out.data(), W.out.size()); W.flushed += W.out.size(); W.f.close(); if (!W.f) failHard("write failed (disk full?)");
    { std::ofstream td(stateDir + "/" + name + ".todo", std::ios::binary | std::ios::trunc); td << W.todo; if (!td) failHard("cannot write todo"); }
    std::filesystem::rename(tmp, certDir + "/" + name + ".cert");
  }
  gBytes += (long long)(W.flushed + (WRITE ? 0 : W.out.size())); gTests += W.tests; gTasksDone++;
}

// resume: keep exactly the finished files reachable from the root file; everything delegated but unfinished is re-queued
static bool resume() {
  namespace fs = std::filesystem;
  if (!fs::exists(certDir + "/root.cert")) return false;
  std::set<std::string> keep; std::deque<std::string> bfs{"root"}; keep.insert("root");
  while (!bfs.empty()) {
    std::string nm = bfs.front(); bfs.pop_front();
    std::ifstream td(stateDir + "/" + nm + ".todo"); if (!td) failHard("missing todo for a finished file");
    int bd; size_t len;
    while (td >> bd >> len) {
      Task t; t.bdepth = bd;
      for (size_t i = 0; i < len; i++) {
        std::string P, sg; td >> P >> sg; vector<int> e(k); for (int j = 0; j < k; j++) td >> e[j];
        uint32_t r = 0; for (int j = 0; j < k; j++) r += (uint32_t)CB[e[j] - 1][j + 1];
        t.path.push_back({sg == "+", r});
      }
      std::string cn = taskName(t.path);
      if (fs::exists(certDir + "/" + cn + ".cert")) { keep.insert(cn); bfs.push_back(cn); } else queueT.push_back(std::move(t));
    }
  }
  int removed = 0;
  for (auto& de : fs::directory_iterator(certDir)) { std::string nm = de.path().stem().string(); if (!keep.count(nm)) { fs::remove(de.path()); removed++; } }
  printf("resume: %zu finished files kept, %d unreachable removed, %zu tasks queued\n", keep.size(), removed, queueT.size());
  return true;
}

int main(int argc, char** argv) {
  if (argc < 4) { fprintf(stderr, "usage: mms n k outdir|- [threads]   env: T=<target>\n"); return 1; }
  n = atoi(argv[1]); k = atoi(argv[2]); std::string outd = argv[3]; NTHREADS = argc > 4 ? atoi(argv[4]) : 1;
  initTables();
  T = (uint32_t)CB[n - 1][k - 1];
  if (getenv("T")) T = (uint32_t)strtoul(getenv("T"), nullptr, 10);
  WRITE = outd != "-";
  bool resumed = false;
  if (WRITE) {
    certDir = outd + "/cert"; stateDir = outd + "/state";
    std::filesystem::create_directories(certDir); std::filesystem::create_directories(stateDir);
    resumed = resume();
  }
  if (!resumed) queueT.push_back(Task{});
  double t0 = now();
  std::atomic<int> alive{NTHREADS};
  vector<std::thread> th;
  for (int i = 0; i < NTHREADS; i++) th.emplace_back([&] {
    LS.assign(N, 0); RS.assign(N, 0);
    while (true) {
      Task t;
      { std::unique_lock<std::mutex> g(qmu); qcv.wait(g, [] { return stopAll || !queueT.empty(); });
        if (queueT.empty()) break;
        t = std::move(queueT.front()); queueT.pop_front(); active++; }
      runTask(t);
      { std::lock_guard<std::mutex> g(qmu); active--; if (active == 0 && queueT.empty()) { stopAll = true; qcv.notify_all(); } }
    }
    alive--;
  });
  { std::lock_guard<std::mutex> g(qmu); if (queueT.empty() && active == 0) { stopAll = true; qcv.notify_all(); } }
  double last = now();
  while (alive > 0) {
    std::this_thread::sleep_for(std::chrono::milliseconds(100));
    if (now() - last > 60) {
      last = now(); size_t q; int a; { std::lock_guard<std::mutex> g(qmu); q = queueT.size(); a = active; }
      double fr; { std::lock_guard<std::mutex> g(fracMu); fr = gFrac; }
      printf("  .. t=%.0fs nodes=%lld leaves=%lld prop+=%lld prop-=%lld tasks=%lld queued=%zu active=%d certMB=%.0f certfail=%lld bareiss=%lld frac=%.6f\n",
             now() - t0, gNodes.load(), gLeafLP.load() + gLeafCount.load(), gPropPos.load(), gPropNeg.load(), gTasksDone.load(), q, a, gBytes.load() / 1e6, certFail.load(), certBareiss.load(), fr);
      fflush(stdout);
    }
  }
  for (auto& t : th) t.join();
  printf("SEARCH COMPLETE n=%d k=%d T=%u nodes=%lld leafLP=%lld leafCount=%lld prop+=%lld prop-=%lld certificates=%lld certfail=%lld bareiss=%lld files=%lld bytes=%lld time=%.1fs (run the checker; this line alone proves nothing)\n",
         n, k, T, gNodes.load(), gLeafLP.load(), gLeafCount.load(), gPropPos.load(), gPropNeg.load(), certOK.load(), certFail.load(), certBareiss.load(), gTasksDone.load(), gBytes.load(), now() - t0);
  return 0;
}
