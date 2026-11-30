// Branch-and-cut for "every sorted x with sum >= 0 has >= T nonnegative k-sums", with strong LP propagation.
// Floating point search. A run is only a PROOF after the emitted certificate passes the independent exact checker.
#include <algorithm>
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
static long long nPivot = 0, nLP = 0, nLPfail = 0;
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
static vector<uint32_t> stk;
static inline bool allPredIn(const Node& s, uint32_t u) { bool ok = true; forPred(u, [&](uint32_t q) { ok &= s.P.get(q); }); return ok; }
static inline bool allSuccIn(const Node& s, uint32_t u) { bool ok = true; forSucc(u, [&](uint32_t q) { ok &= s.Mn.get(q); }); return ok; }
static void addPos(Node& s, uint32_t g) {
  if (s.P.get(g)) return;
  s.Pg.push_back(g);
  stk.clear(); stk.push_back(g); s.P.set(g); s.cntP++;
  static vector<uint32_t> added; added.clear(); added.push_back(g);
  while (!stk.empty()) { uint32_t r = stk.back(); stk.pop_back(); if (s.Mn.get(r)) s.conflict = true;
    forPred(r, [&](uint32_t q) { if (!s.P.get(q)) { s.P.set(q); s.cntP++; stk.push_back(q); added.push_back(q); } }); }
  for (uint32_t r : added) forSucc(r, [&](uint32_t q) { if (!s.P.get(q) && !s.Mn.get(q) && allPredIn(s, q)) s.lo.push_back(q); });
}
static void addNeg(Node& s, uint32_t g) {
  if (s.Mn.get(g)) return;
  s.Mg.push_back(g);
  stk.clear(); stk.push_back(g); s.Mn.set(g); s.cntM++;
  static vector<uint32_t> added; added.clear(); added.push_back(g);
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

static vector<uint32_t> LS, RS;
static double tSum = 0, tLPt = 0;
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

static long long nodes = 0, leafLP = 0, leafCount = 0, propPos = 0, propNeg = 0, nTests = 0;
static int PROP = 1, MAXTEST = 1000000, CLIMB = 1;
static double fracDone = 0, tStart, tLast, tLimit = 1e18;
static bool timedOut = false;

// returns true if node is closed; otherwise sets branch
static bool processNode(Node& s, uint32_t& branch) {
  vector<Col> cols;
  vector<vector<double>> wit;
  double x[64];
  bool dirtyP = true;
  while (true) {
    if (s.cntP >= T) { leafCount++; return true; }
    if (dirtyP) { computeL(s); forceNegatives(s); dirtyP = false; }
    pruneGens(s);
    buildCols(s, cols);
    double t0 = now();
    int res = s.lp.solve(cols, nullptr);
    tLPt += now() - t0;
    if (res == 0) { leafLP++; return true; }
    bool haveX = res == 1;
    if (res < 0) s.lp.init();
    // drop witnesses that no longer satisfy the constraints
    { size_t w = 0; for (size_t i = 0; i < wit.size(); i++) if (validFor(s, wit[i].data())) { if (w != i) wit[w].swap(wit[i]); w++; } wit.resize(w); }
    if (haveX) {
      s.lp.point(x); wit.emplace_back(x, x + n);
      uint32_t c = 0; for (uint32_t r = 0; r < N && c < T; r++) c += val(x, r) >= -1e-9;
      if (c < T) { printf("COUNTEREXAMPLE CANDIDATE count=%u T=%u x=", c, T); for (int i = 0; i < n; i++) printf("%.9g ", x[i]); printf("\n"); exit(2); }
    }
    if (!PROP || !haveX) break;
    cleanCands(s, s.lo); cleanCands(s, s.hi);
    vector<uint32_t> fp, fn;
    t0 = now();
    int tests = 0;
    LP base = s.lp;
    // 1 = forced (the opposite literal is LP-infeasible), 0 = not forced
    auto test = [&](uint32_t a, bool positive) -> int {
      for (size_t i = wit.size(); i-- > 0;) { double v = val(wit[i].data(), a); if (positive ? v <= -1 + 1e-7 : v >= -1e-7) return 0; }
      if (tests >= MAXTEST) return 0;
      tests++; nTests++;
      LP trial = base; Col ex{positive ? NEG : POS, a};
      int r = trial.solve(cols, &ex);
      if (r == 0) return 1;
      if (r == 1) { double z[64]; trial.point(z); if (positive ? val(z, a) <= -1 + 1e-6 : val(z, a) >= -1e-6) wit.emplace_back(z, z + n); if (wit.size() > WMAX) wit.erase(wit.begin(), wit.begin() + WMAX / 3); }
      return 0;
    };
    // Climb from a forced set to a STRONGEST forced set (for positives: raise elements; for negatives: lower them),
    // so that one deduction (and one certificate) covers everything it implies.
    auto probe = [&](uint32_t a, bool positive) {
      vector<uint32_t>& found = positive ? fp : fn;
      for (uint32_t f : found) if (positive ? leq(a, f) : leq(f, a)) return;   // already implied
      if (!test(a, positive)) return;
      uint32_t cur = a;
      if (CLIMB) {
        for (int j = 0; j < k; j++) {           // coordinate-wise, galloping steps
          int step = 1;
          while (step >= 1) {
            const uint8_t* e = el(cur); int v = e[j], w = positive ? v + step : v - step;
            bool ok = positive ? (j == k - 1 ? w < n : w < e[j + 1]) : (j == 0 ? w >= 0 : w > e[j - 1]);
            if (ok) {
              uint32_t nxt = positive ? cur + (uint32_t)(CB[w][j + 1] - CB[v][j + 1]) : cur - (uint32_t)(CB[v][j + 1] - CB[w][j + 1]);
              ok = !s.P.get(nxt) && !s.Mn.get(nxt) && test(nxt, positive);
              if (ok) { cur = nxt; step *= 2; continue; }
            }
            step /= 2;
          }
        }
      }
      found.push_back(cur);
    };
    for (uint32_t a : s.lo) probe(a, true);
    if (fp.empty()) for (uint32_t a : s.hi) probe(a, false);
    tLPt += now() - t0;
    if (fp.empty() && fn.empty()) break;
    for (uint32_t a : fp) { if (s.P.get(a)) continue; addPos(s, a); propPos++; if (s.cntP >= T) break; }
    for (uint32_t a : fn) { if (s.Mn.get(a)) continue; addNeg(s, a); propNeg++; }
    dirtyP = !fp.empty();
  }
  // branching: product rule on the numbers of sets decided by each side
  double t0 = now();
  for (uint32_t r = 0; r < N; r++) RS[r] = !s.Mn.get(r);
  upSum(RS.data());
  tSum += now() - t0;
  double best = -1; uint32_t arg = 0; bool any = false;
  for (uint32_t r = 0; r < N; r++) if (!s.P.get(r) && !s.Mn.get(r)) { double sc = (LS[r] + 1.0) * (RS[r] + 1.0); if (sc > best) { best = sc; arg = r; any = true; } }
  if (!any) { printf("ALL SETS DECIDED with feasible LP: possible counterexample (cntP=%u T=%u)\n", s.cntP, T); exit(3); }
  branch = arg; return false;
}

static void progress(int depth) {
  if (now() - tLast > 30) { tLast = now(); printf("  .. t=%.0fs nodes=%lld depth=%d frac=%.6f tests=%lld pivots=%lld prop+=%lld prop-=%lld leaves=%lld lpfail=%lld tsum=%.0f tlp=%.0f\n", now() - tStart, nodes, depth, fracDone, nTests, nPivot, propPos, propNeg, leafLP + leafCount, nLPfail, tSum, tLPt); fflush(stdout); }
}
static void dfs(Node& s, int depth) {
  if (timedOut) return;
  if (now() - tStart > tLimit) { timedOut = true; return; }
  nodes++; progress(depth);
  uint32_t br;
  if (processNode(s, br)) { fracDone += ldexp(1.0, -depth); return; }
  { Node c = s; addNeg(c, br); dfs(c, depth + 1); }
  addPos(s, br); dfs(s, depth + 1);
}
static void rootInit(Node& s) { s.P.init(); s.Mn.init(); s.lo.push_back(0); s.hi.push_back(N - 1); s.lp.init(); }

static void selfTest() {
  std::mt19937 g(1);
  vector<uint32_t> a(N), b(N), c(N);
  for (uint32_t r = 0; r < N; r++) a[r] = g() % 5;
  b = a; downSum(b.data()); c = a; upSum(c.data());
  for (int t = 0; t < 200; t++) {
    uint32_t r = g() % N; uint32_t d = 0, u = 0;
    for (uint32_t q = 0; q < N; q++) { if (leq(q, r)) d += a[q]; if (leq(r, q)) u += a[q]; }
    if (d != b[r] || u != c[r]) { printf("SELFTEST FAIL at %u: down %u/%u up %u/%u\n", r, b[r], d, c[r], u); exit(1); }
  }
  printf("selftest ok (n=%d k=%d)\n", n, k);
}

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: fast n k [timelimit] ; env: PROP=0/1 T=<target> PROBES=<count> SEED= SELFTEST=1\n"); return 1; }
  n = atoi(argv[1]); k = atoi(argv[2]); if (argc > 3) tLimit = atof(argv[3]);
  initTables(); M_ROWS = n + 1;
  T = (uint32_t)CB[n - 1][k - 1];
  if (getenv("T")) T = (uint32_t)strtoul(getenv("T"), nullptr, 10);
  if (getenv("PROP")) PROP = atoi(getenv("PROP"));
  if (getenv("WANT")) WANT = atoi(getenv("WANT"));
  if (getenv("CLIMB")) CLIMB = atoi(getenv("CLIMB"));
  if (getenv("WMAX")) WMAX = atoi(getenv("WMAX"));
  if (getenv("MAXTEST")) MAXTEST = atoi(getenv("MAXTEST"));
  if (getenv("SELFTEST")) { selfTest(); return 0; }
  LS.assign(N, 0); RS.assign(N, 0);
  tStart = tLast = now();
  Node root; rootInit(root);
  int probes = getenv("PROBES") ? atoi(getenv("PROBES")) : 0;
  if (probes > 0) {
    std::mt19937_64 rng(1000003ULL * (getenv("SEED") ? atoi(getenv("SEED")) : 1) + n * 100 + k);
    for (int p = 0; p < probes && now() - tStart < tLimit; p++) {
      Node s = root; int depth = 0; double est = 0, w = 1; uint32_t br; double t0 = now(); double cost = 0;
      while (true) { est += w; nodes++; double t1 = now(); bool closed = processNode(s, br); cost += w * (now() - t1); if (closed) break; w *= 2; if (rng() & 1) addPos(s, br); else addNeg(s, br); depth++; }
      printf("EST %.6g %d %.6g %.3f\n", est, depth, cost, now() - t0); fflush(stdout);
    }
    return 0;
  }
  dfs(root, 0);
  printf("%s n=%d k=%d T=%u nodes=%lld leafLP=%lld leafCount=%lld prop+=%lld prop-=%lld tests=%lld lps=%lld pivots=%lld lpfail=%lld frac=%.6f tsum=%.1fs tlp=%.1fs time=%.1fs\n",
         timedOut ? "TIMEOUT" : "CLOSED(float)", n, k, T, nodes, leafLP, leafCount, propPos, propNeg, nTests, nLP, nPivot, nLPfail, fracDone, tSum, tLPt, now() - tStart);
  return 0;
}
