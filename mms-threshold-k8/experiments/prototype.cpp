// Feasibility-probe branch-and-cut for g(n,k) >= C(n-1,k-1) (MMS).  Floating point: NOT a proof.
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
using namespace std;
static int n, k;
static uint64_t C[64][16];
static uint32_t N, T;
static vector<uint8_t> S;                 // N*k elements, colex order, increasing
static vector<vector<uint32_t>> stepI, stepP; // zeta passes
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
static inline const uint8_t* setp(uint32_t r) { return &S[(size_t)r * k]; }
static inline uint32_t rankOf(const uint8_t* s) { uint64_t r = 0; for (int j = 0; j < k; j++) r += C[s[j]][j + 1]; return (uint32_t)r; }
template <class F> static inline void forPred(uint32_t r, F f) {   // decrease one coordinate
  const uint8_t* s = setp(r);
  for (int j = 0; j < k; j++) { int v = s[j]; if (j == 0 ? v > 0 : v - 1 > s[j - 1]) f(r - (uint32_t)C[v - 1][j]); }
}
template <class F> static inline void forSucc(uint32_t r, F f) {   // increase one coordinate
  const uint8_t* s = setp(r);
  for (int j = 0; j < k; j++) { int v = s[j]; if (j == k - 1 ? v + 1 < n : v + 1 < s[j + 1]) f(r + (uint32_t)C[v][j]); }
}
static void init() {
  for (int a = 0; a < 64; a++) { C[a][0] = 1; for (int b = 1; b < 16; b++) C[a][b] = a ? C[a - 1][b - 1] + C[a - 1][b] : 0; }
  N = (uint32_t)C[n][k]; T = (uint32_t)C[n - 1][k - 1];
  S.resize((size_t)N * k);
  vector<int> c(k); for (int j = 0; j < k; j++) c[j] = j;
  for (uint32_t r = 0; r < N; r++) {
    for (int j = 0; j < k; j++) S[(size_t)r * k + j] = c[j];
    int j = 0; while (j < k - 1 && c[j] + 1 == c[j + 1]) j++;
    c[j]++; for (int i = 0; i < j; i++) c[i] = i;
  }
  // passes over cells (j,h=v-j) of the grid poset ordered by (h,-j)
  for (int h = 1; h <= n - k; h++)
    for (int j = k - 1; j >= 0; j--) {
      int v = h + j; vector<uint32_t> I, P;
      for (uint32_t r = 0; r < N; r++) { const uint8_t* s = setp(r); if (s[j] != v) continue; if (j == 0 ? v > 0 : v - 1 > s[j - 1]) { I.push_back(r); P.push_back(r - (uint32_t)C[v - 1][j]); } }
      stepI.push_back(move(I)); stepP.push_back(move(P));
    }
}
static void downsum(vector<uint32_t>& g) {  // g[S] <- sum_{T<=S} g[T]
  for (size_t p = 0; p < stepI.size(); p++) { const uint32_t* I = stepI[p].data(); const uint32_t* P = stepP[p].data(); size_t m = stepI[p].size(); for (size_t i = 0; i < m; i++) g[I[i]] += g[P[i]]; }
}
static void upsum(vector<uint32_t>& g) {    // g[S] <- sum_{T>=S} g[T]
  for (size_t p = stepI.size(); p-- > 0;) { const uint32_t* I = stepI[p].data(); const uint32_t* P = stepP[p].data(); size_t m = stepI[p].size(); for (size_t i = 0; i < m; i++) g[P[i]] += g[I[i]]; }
}
// ---------- LP: feasibility of {x nonincreasing, sum x>=0, x(P)>=0, x(M)<=-1} by phase-1 revised simplex on the Farkas system
static long long nlp = 0, npiv = 0, lpfail = 0;
static int REM = 1, QIDX = 0, CASEQ = 0; static uint64_t GG = 0; static long long leafRem = 0;
static int BR = 0; static vector<uint32_t> statUp;
static vector<uint8_t> hasQ; static vector<uint32_t> gq;
struct LP {
  // returns 1 feasible (x filled), 0 infeasible
  static int solve(const vector<uint32_t>& P, const vector<uint32_t>& M, vector<double>& x) {
    nlp++;
    int R = n + 1; int nmono = n - 1; int ncol = nmono + 1 + (int)P.size() + (int)M.size() + (REM ? 1 : 0) + (CASEQ ? 1 : 0); int QC = REM ? ncol - 1 - (CASEQ ? 1 : 0) : -1; int PC = CASEQ ? ncol - 1 : -1;
    static vector<double> Bi, xb, cb, pi, d;
    Bi.assign((size_t)R * R, 0); xb.assign(R, 0); cb.assign(R, 1.0); pi.assign(R, 0); d.assign(R, 0);
    vector<int> basis(R, -1);  // -1 = artificial
    for (int i = 0; i < R; i++) Bi[(size_t)i * R + i] = 1;
    xb[n] = 1.0;
    // tiny perturbation against degeneracy
    for (int i = 0; i < n; i++) xb[i] = 1e-11 * (1 + ((i * 7919) % 101));
    int P0 = nmono + 1, M0 = P0 + (int)P.size();
    int it = 0; int itmax = 50 * R + 4000; bool bland = false;
    while (true) {
      for (int j = 0; j < R; j++) pi[j] = 0;
      for (int i = 0; i < R; i++) if (cb[i] != 0) for (int j = 0; j < R; j++) pi[j] += cb[i] * Bi[(size_t)i * R + j];
      // reduced cost = -pi . a_col
      int enter = -1; double best = -1e-9;
      for (int c = 0; c < ncol; c++) {
        double v;
        if (c == QC) v = pi[QIDX];
        else if (c == PC) v = -pi[QIDX - 1];
        else if (c < nmono) v = pi[c + 1] - pi[c];
        else if (c == nmono) { v = 0; for (int i = 0; i < n; i++) v -= pi[i]; }
        else if (c < M0) { const uint8_t* s = setp(P[c - P0]); v = 0; for (int j = 0; j < k; j++) v -= pi[s[j]]; }
        else { const uint8_t* s = setp(M[c - M0]); v = pi[n]; for (int j = 0; j < k; j++) v += pi[s[j]]; }
        double rc = -v;
        if (rc < best) { best = rc; enter = c; if (bland) break; }
      }
      double obj = 0; for (int i = 0; i < R; i++) obj += cb[i] * xb[i];
      if (enter < 0) {
        if (obj > 1e-7) { double p0 = pi[n]; x.assign(n, 0); for (int i = 0; i < n; i++) x[i] = pi[i] / p0; return 1; }
        return 0;
      }
      // d = Bi * a_enter
      for (int i = 0; i < R; i++) {
        const double* row = &Bi[(size_t)i * R]; double v;
        if (enter == QC) v = row[QIDX];
        else if (enter == PC) v = -row[QIDX - 1];
        else if (enter < nmono) v = row[enter + 1] - row[enter];
        else if (enter == nmono) { v = 0; for (int t = 0; t < n; t++) v -= row[t]; }
        else if (enter < M0) { const uint8_t* s = setp(P[enter - P0]); v = 0; for (int j = 0; j < k; j++) v -= row[s[j]]; }
        else { const uint8_t* s = setp(M[enter - M0]); v = row[n]; for (int j = 0; j < k; j++) v += row[s[j]]; }
        d[i] = v;
      }
      int leave = -1; double bt = 1e300, bpiv = 0;
      for (int i = 0; i < R; i++) if (d[i] > 1e-9) { double t = max(0.0, xb[i]) / d[i]; if (t < bt - 1e-12 || (t < bt + 1e-12 && d[i] > bpiv)) { bt = t; leave = i; bpiv = d[i]; } }
      if (leave < 0) { lpfail++; return 1 + (x.assign(n, 0), 0); }
      double piv = d[leave];
      double* lr = &Bi[(size_t)leave * R];
      for (int j = 0; j < R; j++) lr[j] /= piv;
      xb[leave] /= piv;
      for (int i = 0; i < R; i++) if (i != leave && fabs(d[i]) > 1e-13) { double f = d[i]; double* row = &Bi[(size_t)i * R]; for (int j = 0; j < R; j++) row[j] -= f * lr[j]; xb[i] -= f * xb[leave]; }
      basis[leave] = enter; cb[leave] = 0; npiv++;
      if (++it > itmax / 2) bland = true;
      if (it > 4 * itmax) { lpfail++; x.assign(n, 0); return 1; }
    }
  }
};
static inline double val(const vector<double>& x, uint32_t r) { const uint8_t* s = setp(r); double v = 0; for (int j = 0; j < k; j++) v += x[s[j]]; return v; }

struct Gens { vector<uint32_t> P, M; };
static vector<uint8_t> Pc, Mc;
static vector<uint32_t> g1, g2;
static void closeP(vector<uint32_t>& P) {   // down-closure; reduce to maximal generators
  memset(Pc.data(), 0, N); vector<uint8_t> hasAbove(N, 0);
  for (uint32_t r : P) Pc[r] = 1;
  for (uint32_t r = N; r-- > 0;) if (Pc[r]) forPred(r, [&](uint32_t q) { Pc[q] = 1; hasAbove[q] = 1; });
  vector<uint32_t> out; for (uint32_t r : P) if (!hasAbove[r]) out.push_back(r);
  sort(out.begin(), out.end()); out.erase(unique(out.begin(), out.end()), out.end()); P.swap(out);
}
static void closeM(vector<uint32_t>& M) {   // up-closure; reduce to minimal generators
  memset(Mc.data(), 0, N); vector<uint8_t> hasBelow(N, 0);
  for (uint32_t r : M) Mc[r] = 1;
  for (uint32_t r = 0; r < N; r++) forPred(r, [&](uint32_t q) { if (Mc[q]) { Mc[r] = 1; hasBelow[r] = 1; } });
  vector<uint32_t> out; for (uint32_t r : M) if (!hasBelow[r]) out.push_back(r);
  sort(out.begin(), out.end()); out.erase(unique(out.begin(), out.end()), out.end()); M.swap(out);
}
static int CAP = 12;
static long long leafLP = 0, leafCnt = 0, leafOv = 0;
static size_t maxGen = 0;
// returns true if node is closed; else sets branch
static bool process(Gens& G, uint32_t& branch) {
  vector<double> x, y;
  bool needP = true, needM = true;
  while (true) {
    if (needP) { closeP(G.P); needP = false; }
    if (needM) { closeM(G.M); needM = false; }
    uint32_t cnt = 0; bool ov = false;
    for (uint32_t r = 0; r < N; r++) { cnt += Pc[r]; ov |= (Pc[r] & Mc[r]); }
    if (ov) { leafOv++; return true; }
    if (cnt >= T) { leafCnt++; return true; }
    uint32_t cq = 0; if (REM) { for (uint32_t r = 0; r < N; r++) cq += (Pc[r] & hasQ[r]); if (cq + GG >= T) { leafRem++; return true; } }
    for (uint32_t r = 0; r < N; r++) g1[r] = !Pc[r];
    downsum(g1);
    if (REM) { for (uint32_t r = 0; r < N; r++) gq[r] = (!Pc[r]) & hasQ[r]; downsum(gq); }
    uint32_t need = T - cnt; uint32_t needq = REM ? (uint32_t)(T - GG - cq) : 0; vector<uint32_t> forced;
    auto isF = [&](uint32_t r) { return g1[r] >= need || (REM && gq[r] >= needq); };
    for (uint32_t r = 0; r < N; r++) if (!Pc[r] && !Mc[r] && isF(r)) {
      bool minimal = true; forPred(r, [&](uint32_t q) { if (!Pc[q] && !Mc[q] && isF(q)) minimal = false; });
      if (minimal) forced.push_back(r);
    }
    if (!forced.empty()) { G.M.insert(G.M.end(), forced.begin(), forced.end()); needM = true; continue; }
    maxGen = max(maxGen, G.P.size() + G.M.size());
    if (!LP::solve(G.P, G.M, x)) { leafLP++; return true; }
    { uint32_t c = 0; for (uint32_t r = 0; r < N; r++) c += (val(x, r) >= -1e-7);
      if (c < T) { printf("COUNTEREXAMPLE? count=%u T=%u x=", c, T); for (double v : x) printf("%g ", v); printf("\n"); exit(2); } }
    // LP propagation on frontier
    bool changed = false;
    if (CAP > 0) {
      for (uint32_t r = 0; r < N; r++) g2[r] = !Mc[r];
      upsum(g2);
      vector<pair<uint32_t, uint32_t>> lo, hi;
      for (uint32_t r = 0; r < N; r++) if (!Pc[r] && !Mc[r]) {
        bool mn = true; forPred(r, [&](uint32_t q) { if (!Pc[q]) mn = false; });
        if (mn) lo.push_back({g1[r], r});
        bool mx = true; forSucc(r, [&](uint32_t q) { if (!Mc[q]) mx = false; });
        if (mx) hi.push_back({g2[r], r});
      }
      sort(lo.rbegin(), lo.rend()); sort(hi.rbegin(), hi.rend());
      vector<vector<double>> wit{x};
      int tried = 0;
      for (auto& pr : lo) { if (tried >= CAP) break; uint32_t a = pr.second; bool sat = false; for (auto& w : wit) if (val(w, a) <= -1 + 1e-7) { sat = true; break; } if (sat) continue;
        tried++; vector<uint32_t> M2 = G.M; M2.push_back(a);
        if (!LP::solve(G.P, M2, y)) { G.P.push_back(a); needP = true; changed = true; } else wit.push_back(y); }
      if (changed) continue;
      tried = 0;
      for (auto& pr : hi) { if (tried >= CAP) break; uint32_t a = pr.second; bool sat = false; for (auto& w : wit) if (val(w, a) >= -1e-7) { sat = true; break; } if (sat) continue;
        tried++; vector<uint32_t> P2 = G.P; P2.push_back(a);
        if (!LP::solve(P2, G.M, y)) { G.M.push_back(a); needM = true; changed = true; } else wit.push_back(y); }
      if (changed) continue;
    }
    break;
  }
  uint32_t cnt = 0, cq = 0, und = 0; for (uint32_t r = 0; r < N; r++) { cnt += Pc[r]; und += !(Pc[r] | Mc[r]); if (REM) cq += Pc[r] & hasQ[r]; }
  for (uint32_t r = 0; r < N; r++) g1[r] = !(Pc[r] | Mc[r]);
  if (BR < 2) for (uint32_t r = 0; r < N; r++) g1[r] = !Pc[r];
  downsum(g1);
  if (REM && BR >= 2) { for (uint32_t r = 0; r < N; r++) gq[r] = (!Pc[r]) & hasQ[r]; downsum(gq); }
  for (uint32_t r = 0; r < N; r++) g2[r] = (BR < 2) ? !Mc[r] : !(Pc[r] | Mc[r]);
  upsum(g2);
  double needA = double(T - cnt), needQ = REM ? double(T - GG - cq) : 1;
  double best = -1; uint32_t arg = 0; bool any = false;
  for (uint32_t r = 0; r < N; r++) if (!Pc[r] && !Mc[r]) {
    double a = g1[r], b = g2[r]; double sc;
    if (BR >= 6) {   // cheap rules: second factor is a precomputed constant, so no up-sum is needed
      double u = statUp[r];
      if (BR == 6) sc = (a + 1) * (u + 1);
      else if (BR == 7) sc = (a + 1) * sqrt(u + 1);
      else if (BR == 8) sc = sqrt(a + 1) * (u + 1);
      else if (BR == 9) { sc = a; }
      else sc = (a + 1) * pow(u + 1, 0.75);
    }
    else if (BR == 0) sc = min(a, b) * 1e9 + max(a, b);
    else if (BR == 1) sc = (a + 1) * (b + 1);
    else {
      double an = a / needA; if (REM) an = max(an, gq[r] / needQ);
      double bn = b / und;
      if (BR == 2) sc = (an + 1e-6) * (bn + 1e-6);
      else if (BR == 3) sc = min(an, bn) + 1e-6 * max(an, bn);
      else if (BR == 4) sc = (an + 1e-6) * sqrt(bn + 1e-9);
      else sc = sqrt(an + 1e-9) * (bn + 1e-6);
    }
    if (sc > best) { best = sc; arg = r; any = true; }
  }
  if (!any) { printf("fully determined with fewer than T nonneg: unexpected\n"); exit(3); }
  branch = arg; return false;
}
static long long nodes = 0; static double fracDone = 0, t0, lastRep, tlim;
static bool timedOut = false;
static void dfs(Gens G, int depth) {
  if (timedOut) return;
  if (now() - t0 > tlim) { timedOut = true; return; }
  nodes++;
  if (now() - lastRep > 30) { lastRep = now(); fprintf(stdout, "  .. t=%.0fs nodes=%lld depth=%d frac=%.5f lps=%lld\n", now() - t0, nodes, depth, fracDone, nlp); fflush(stdout); }
  uint32_t br;
  if (process(G, br)) { fracDone += ldexp(1.0, -depth); return; }
  { Gens H = G; H.P.push_back(br); dfs(move(H), depth + 1); }
  G.M.push_back(br); dfs(move(G), depth + 1);
}
int main(int argc, char** argv) {
  if (argc < 5) { fprintf(stderr, "usage: n k timelimit CAP [probes]\n"); return 1; }
  n = atoi(argv[1]); k = atoi(argv[2]); tlim = atof(argv[3]); CAP = atoi(argv[4]);
  int probes = argc > 5 ? atoi(argv[5]) : 0;
  if (getenv("REM")) REM = atoi(getenv("REM"));
  if (getenv("BR")) BR = atoi(getenv("BR"));
  double ts = now(); init(); Pc.assign(N, 0); Mc.assign(N, 0); g1.assign(N, 0); g2.assign(N, 0);
  fprintf(stdout, "n=%d k=%d N=%u T=%u init=%.1fs\n", n, k, N, T, now() - ts); fflush(stdout);
  // removal bound: x_v<=0 and MMS(n-1,k) => at least GG=C(n-2,k-1) nonneg k-sets avoid v.
  // QIDX: smallest 0-based index with x<=0 forced because C(QIDX+1,k) >= T (else that many sets are nonneg)
  GG = C[n - 2][k - 1]; { int v = k; while (C[v][k] < T) v++; QIDX = v - 1; if (getenv("CASE")) { CASEQ = atoi(getenv("CASE")); QIDX = CASEQ - 1; REM = 1; } }
  hasQ.assign(N, 0); gq.assign(N, 0); for (uint32_t r = 0; r < N; r++) for (int j = 0; j < k; j++) if (setp(r)[j] == QIDX) hasQ[r] = 1;
  printf("REM=%d q(1-based)=%d G=%llu budget=%llu\n", REM, QIDX + 1, (unsigned long long)GG, (unsigned long long)(T - GG));
  if (BR >= 6) { statUp.assign(N, 1); upsum(statUp); }
  // root: {0, n-k+1..n-1} must be negative, else all k-sets containing element 0 are nonneg
  Gens root; uint8_t s0[16]; s0[0] = 0; for (int j = 1; j < k; j++) s0[j] = n - k + j; root.M.push_back(rankOf(s0));
  // case split: CASEQ = q means x_{q-1} >= 0 >= x_q (1-based)
  if (CASEQ && CASEQ - 1 >= k) { uint8_t s1[16]; for (int j = 0; j < k; j++) s1[j] = CASEQ - 1 - k + j; root.P.push_back(rankOf(s1)); }
  t0 = lastRep = now();
  if (probes > 0) {   // Knuth random-probe estimate of tree size (does not search the tree)
    mt19937_64 rng(12345 + n * 100 + k + (getenv("SEED") ? 7919u * atoi(getenv("SEED")) : 0u)); double sum = 0, sumd = 0; int done = 0; vector<double> ests;
    for (int p = 0; p < probes && now() - t0 < tlim; p++) {
      Gens G = root; int depth = 0; double est = 0, w = 1; uint32_t br;
      while (true) { est += w; nodes++; if (process(G, br)) break; w *= 2; if (rng() & 1) G.P.push_back(br); else G.M.push_back(br); depth++; }
      sum += est; sumd += depth; done++; ests.push_back(est); printf("EST %.6g %d\n", est, depth); fflush(stdout);
      if (done % 10 == 0 || now() - lastRep > 30) { lastRep = now(); sort(ests.begin(), ests.end()); printf("  probes=%d mean_est=%.3g median_est=%.3g avg_depth=%.1f sec/node=%.4f\n", done, sum / done, ests[ests.size() / 2], sumd / done, (now() - t0) / nodes); fflush(stdout); }
    }
    sort(ests.begin(), ests.end());
    printf("PROBE n=%d k=%d probes=%d mean_nodes=%.4g median=%.3g max=%.3g avg_depth=%.1f sec/node=%.4f lps/node=%.1f lpfail=%lld\n", n, k, done, sum / done, ests[ests.size() / 2], ests.back(), sumd / done, (now() - t0) / nodes, (double)nlp / nodes, lpfail);
    return 0;
  }
  dfs(root, 0);
  printf("leafRem=%lld\n", leafRem);
  printf("%s n=%d k=%d nodes=%lld leafLP=%lld leafCount=%lld leafOverlap=%lld lps=%lld pivots=%lld lpfail=%lld maxgens=%zu frac=%.5f time=%.1fs\n", timedOut ? "TIMEOUT" : "CLOSED(float)", n, k, nodes, leafLP, leafCnt, leafOv, nlp, npiv, lpfail, maxGen, fracDone, now() - t0);
}
