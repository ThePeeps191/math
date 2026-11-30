#!/usr/bin/env python3
"""Tests for check.cpp (MMSCERT v1, with D leaves).  Standard library only.

    python test_checker.py              all tests + benchmark
    python test_checker.py --no-bench   skip the benchmark

Everything here is written from ../notes/CERT_SPEC.md.  It contains
  * brute-force oracles for |U(G)| (down-closure, the raw definition, a
    determinant formula, and a small C++ enumerator for n=39, k=8),
  * a certificate generator with its own exact rational phase-1 simplex,
  * a naive reference checker used for differential fuzzing,
  * hand-built valid certificates and many invalid ones.  Every rejection test
    also asserts the REASON, so that a test cannot pass for the wrong cause.
The checker is rebuilt from source into a temporary directory on every run.
"""
import itertools
import math
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
CXX = "g++-16"
CXXFLAGS = ["-O3", "-march=native", "-std=c++20"]
TMP = None      # set in main()
CHECK = None    # path of the checker binary

N_CHECKS = 0
FAILURES = []


def expect(cond, what):
    global N_CHECKS
    N_CHECKS += 1
    if not cond:
        FAILURES.append(what)
        if len(FAILURES) <= 25:
            print("  FAIL:", what)


def section(title):
    print(f"[{time.strftime('%H:%M:%S')}] {title}", flush=True)


# --------------------------------------------------------------------------
# |U(G)|: calling the checker, and independent oracles
# --------------------------------------------------------------------------
def count_many(n, k, families):
    """Run `check --count`; returns a list of (size, microseconds, states)."""
    text = "".join(
        f"{len(f)} " + " ".join(str(e) for g in f for e in g) + "\n" for f in families)
    r = subprocess.run([CHECK, "--count", str(n), str(k)], input=text,
                       capture_output=True, text=True, timeout=600)
    if r.returncode != 0:
        raise RuntimeError(f"--count failed: {r.stderr}")
    out = [line.split() for line in r.stdout.splitlines()]
    assert len(out) == len(families), "wrong number of answers"
    return [(int(a), float(b), int(c)) for a, b, c in out]


def below(t, g):
    return all(a <= b for a, b in zip(t, g))


class Lattice:
    """All k-subsets of {1..n}; down[i] = bitmask of the sets <= set number i,
    built through the cover relation (lower one element by one)."""

    def __init__(self, n, k):
        self.n, self.k = n, k
        self.sets = list(itertools.combinations(range(1, n + 1), k))  # lex order
        self.index = {s: i for i, s in enumerate(self.sets)}
        self.down = []
        for i, s in enumerate(self.sets):
            mask = 1 << i
            for j in range(k):
                v = s[j] - 1
                if v >= 1 and (j == 0 or v > s[j - 1]):
                    mask |= self.down[self.index[s[:j] + (v,) + s[j + 1:]]]
            self.down.append(mask)

    def U_mask(self, family):
        mask = 0
        for g in family:
            mask |= self.down[self.index[tuple(g)]]
        return mask

    def U(self, family):
        return self.U_mask(family).bit_count()


@lru_cache(maxsize=None)
def lattice(n, k):
    return Lattice(n, k)


def U_bfs(family):
    """Brute force by walking the whole down-set; cost proportional to |U|."""
    seen = set(map(tuple, family))
    stack = list(seen)
    while stack:
        s = stack.pop()
        for j in range(len(s)):
            v = s[j] - 1
            if v >= 1 and (j == 0 or v > s[j - 1]):
                u = s[:j] + (v,) + s[j + 1:]
                if u not in seen:
                    seen.add(u)
                    stack.append(u)
    return len(seen)


def U_definition(n, k, family):
    return sum(1 for t in itertools.combinations(range(1, n + 1), k)
               if any(below(t, g) for g in family))


def det(matrix):
    m = [[Fraction(v) for v in row] for row in matrix]
    d = Fraction(1)
    for c in range(len(m)):
        p = next((r for r in range(c, len(m)) if m[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            m[c], m[p] = m[p], m[c]
            d = -d
        d *= m[c][c]
        for r in range(c + 1, len(m)):
            f = m[r][c] / m[c][c]
            for cc in range(c, len(m)):
                m[r][cc] -= f * m[c][cc]
    assert d.denominator == 1
    return d.numerator


@lru_cache(maxsize=None)
def U_single(g):
    """#{T <= g}: Gessel-Viennot / Kreweras determinant."""
    def C(a, b):
        return math.comb(a, b) if 0 <= b <= a else 0
    k = len(g)
    return det([[C(g[i] - (i + 1) + 1, j - i + 1) for j in range(k)] for i in range(k)])


def U_inclusion_exclusion(family):
    total = 0
    meets = {}
    for mask in range(1, 1 << len(family)):
        low = (mask & -mask).bit_length() - 1
        rest = mask & (mask - 1)
        g = tuple(family[low]) if rest == 0 else tuple(map(min, meets[rest], family[low]))
        meets[mask] = g
        total += (-1) ** (bin(mask).count("1") + 1) * U_single(g)
    return total


BRUTE_CPP = r"""
// Brute force straight from the definition: enumerate every k-subset T of
// {1..n} and ask whether some generator dominates it.
#include <cstdio>
#include <vector>
int main() {
    int n, k, m;
    while (std::scanf("%d %d %d", &n, &k, &m) == 3) {
        std::vector<int> g(m * k), t(k);
        for (int& x : g) if (std::scanf("%d", &x) != 1) return 1;
        for (int i = 0; i < k; ++i) t[i] = i + 1;
        long long count = 0;
        for (;;) {
            bool in = false;
            for (int a = 0; a < m && !in; ++a) {
                int j = 0;
                while (j < k && t[j] <= g[a * k + j]) ++j;
                in = (j == k);
            }
            count += in;
            int i = k - 1;
            while (i >= 0 && t[i] == n - k + 1 + i) --i;
            if (i < 0) break;
            ++t[i];
            for (int j = i + 1; j < k; ++j) t[j] = t[j - 1] + 1;
        }
        std::printf("%lld\n", count);
    }
}
"""


def random_set(rng, n, k):
    return tuple(sorted(rng.sample(range(1, n + 1), k)))


def maximal(family):
    f = set(map(tuple, family))
    return [g for g in f if not any(h != g and below(g, h) for h in f)]


def test_primitive():
    rng = random.Random(20260101)
    section("|U(G)|: exhaustive over ALL families for tiny (n,k)")
    total = 0
    for n, k in [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2),
                 (4, 3), (4, 4), (5, 2), (5, 3), (6, 2), (6, 4)]:
        L = lattice(n, k)
        fams = [[L.sets[i] for i in range(len(L.sets)) if mask >> i & 1]
                for mask in range(1 << len(L.sets))]
        got = count_many(n, k, fams)
        bad = sum(1 for f, r in zip(fams, got) if r[0] != L.U(f))
        expect(bad == 0, f"exhaustive n={n} k={k}: {bad} mismatches")
        total += len(fams)
    print(f"  {total} families compared")

    section("|U(G)|: the down-closure oracle agrees with the raw definition")
    for _ in range(300):
        n = rng.randint(1, 10)
        k = rng.randint(1, n)
        f = [random_set(rng, n, k) for _ in range(rng.randint(0, 6))]
        a, b, c = lattice(n, k).U(f), U_definition(n, k, f), U_bfs(f)
        expect(a == b == c, f"oracle disagreement {n} {k} {f}: {a} {b} {c}")

    section("|U(G)|: random instances, n <= 14, against brute force")
    groups = {}
    for _ in range(12000):
        n = rng.randint(1, 14)
        k = rng.randint(1, n)
        m = rng.choice([0, 1, 1, 2, 2, 3, 4, 6, 8, 12, 20, 35, 60, 90, 150])
        L = lattice(n, k)
        mode = rng.random()
        if mode < 0.5:
            f = [rng.choice(L.sets) for _ in range(m)]
        elif mode < 0.8:  # one rank level: forced antichain
            r = rng.randint(sum(L.sets[0]), sum(L.sets[-1]))
            level = [s for s in L.sets if sum(s) == r]
            f = [rng.choice(level) for _ in range(m)]
        else:  # many duplicates and comparable pairs
            base = [rng.choice(L.sets) for _ in range(max(1, m // 4))]
            f = [rng.choice(base) if rng.random() < 0.5 else
                 tuple(map(min, rng.choice(base), rng.choice(L.sets))) for _ in range(m)]
        groups.setdefault((n, k), []).append(f)
    total = 0
    for (n, k), fams in groups.items():
        L = lattice(n, k)
        got = count_many(n, k, fams)
        bad = [(f, r[0], L.U(f)) for f, r in zip(fams, got) if r[0] != L.U(f)]
        expect(not bad, f"random n={n} k={k}: {bad[:1]}")
        total += len(fams)
    print(f"  {total} random families compared")

    section("|U(G)|: big antichains (multi-word bitsets), n=16..18")
    widths = [63, 64, 65, 100, 127, 128, 129, 200, 255, 256, 257, 350, 511, 512, 513]
    for n, k in [(16, 8), (17, 5)]:
        L = lattice(n, k)
        levels = {}
        for s in L.sets:
            levels.setdefault(sum(s), []).append(s)
        biggest = max(levels.values(), key=len)
        fams, sizes = [], []
        for w in widths:
            if w <= len(biggest):
                for _ in range(6):
                    f = rng.sample(biggest, w)
                    if rng.random() < 0.5:
                        f += [rng.choice(L.sets) for _ in range(rng.randint(0, 80))]
                        rng.shuffle(f)
                    fams.append(f)
                    sizes.append(w)
        got = count_many(n, k, fams)
        for w, f, r in zip(sizes, fams, got):
            expect(r[0] == L.U(f), f"big antichain n={n} k={k} width>={w}: {r[0]} != {L.U(f)}")
        print(f"  n={n} k={k}: {len(fams)} families, antichain sizes up to {max(sizes)}")

    section("|U(G)|: widest engines (antichains 600..4096) and the cap, n=20 k=10")
    levels = {}
    for s in itertools.combinations(range(1, 21), 10):
        levels.setdefault(sum(s), []).append(s)
    mid = max(levels.values(), key=len)
    print(f"  largest rank level has {len(mid)} sets")
    fams = [rng.sample(mid, w) for w in (600, 1024, 1025, 2048, 2049, 4096)]
    got = count_many(20, 10, fams)
    for f, r in zip(fams, got):
        want = U_bfs(f)
        expect(r[0] == want, f"width {len(f)}: {r[0]} != {want}")
    try:
        count_many(20, 10, [rng.sample(mid, 4097)])
        expect(False, "antichain of 4097 was not rejected")
    except RuntimeError as e:
        expect("resource limit" in str(e), f"cap: wrong error {e}")

    section("|U(G)|: elements up to 64 (bit 63) with small k")
    for n, k, reps in [(39, 2, 300), (39, 3, 200), (64, 2, 200), (64, 3, 60)]:
        L = lattice(n, k)
        fams = [[random_set(rng, n, k) for _ in range(rng.randint(0, 150))] for _ in range(reps)]
        fams += [[s for s in L.sets if sum(s) == n]]
        got = count_many(n, k, fams)
        bad = sum(1 for f, r in zip(fams, got) if r[0] != L.U(f))
        expect(bad == 0, f"n={n} k={k}: {bad} mismatches")

    section("|U(G)|: edge cases")
    for n, k in [(1, 1), (8, 1), (8, 8), (39, 8), (39, 1), (39, 39), (64, 1), (64, 64),
                 (64, 32), (64, 63), (64, 2), (39, 38)]:
        lo, hi = tuple(range(1, k + 1)), tuple(range(n - k + 1, n + 1))
        fams = [[], [lo], [hi], [lo, hi], [hi, hi, hi], [lo] * 70]
        want = [0, 1, math.comb(n, k), math.comb(n, k), math.comb(n, k), 1]
        got = [r[0] for r in count_many(n, k, fams)]
        expect(got == want, f"edge n={n} k={k}: {got} != {want}")

    section("|U(G)|: single generators vs determinant formula (up to n=64, k=32)")
    for n, k, reps in [(39, 8, 400), (64, 8, 100), (64, 32, 60), (50, 25, 60), (64, 60, 40)]:
        fams = [[random_set(rng, n, k)] for _ in range(reps)]
        got = count_many(n, k, fams)
        bad = sum(1 for f, r in zip(fams, got) if r[0] != U_single(f[0]))
        expect(bad == 0, f"determinant n={n} k={k}: {bad} mismatches")

    section("|U(G)|: n=39 k=8 (and 64/32) vs inclusion-exclusion, |G| <= 9")
    for n, k, reps in [(39, 8, 150), (64, 32, 4)]:
        fams = [[random_set(rng, n, k) for _ in range(rng.randint(2, 9 if k == 8 else 6))]
                for _ in range(reps)]
        got = count_many(n, k, fams)
        bad = sum(1 for f, r in zip(fams, got) if r[0] != U_inclusion_exclusion(f))
        expect(bad == 0, f"incl-excl n={n} k={k}: {bad} mismatches")

    section("|U(G)|: n=39 k=8 vs full enumeration of all C(39,8) sets (C++, from the definition)")
    src = os.path.join(TMP, "brute.cpp")
    with open(src, "w") as fh:
        fh.write(BRUTE_CPP)
    brute = os.path.join(TMP, "brute")
    subprocess.run([CXX, *CXXFLAGS, "-o", brute, src], check=True)
    level = lambda r: _rejection(rng, lambda: random_set(rng, 39, 8), lambda g: sum(g) == r)
    near_t = lambda: _rejection(rng, lambda: random_set(rng, 39, 8),
                                lambda g: math.comb(38, 7) // 4 <= U_single(g) < math.comb(38, 7))
    fams = [[random_set(rng, 39, 8)],
            [random_set(rng, 39, 8) for _ in range(20)],
            [near_t() for _ in range(40)],
            [near_t() for _ in range(80)],
            [level(160) for _ in range(20)],
            [level(160) for _ in range(40)],
            [level(160) for _ in range(80)],
            [level(190) for _ in range(150)]]

    def run_brute(f):
        text = f"39 8 {len(f)} " + " ".join(str(e) for g in f for e in g)
        return int(subprocess.run([brute], input=text, capture_output=True, text=True,
                                  check=True).stdout)
    with ThreadPoolExecutor(max_workers=8) as pool:
        wants = list(pool.map(run_brute, fams))
    gots = count_many(39, 8, fams)
    for f, w, r in zip(fams, wants, gots):
        expect(r[0] == w, f"n=39 enumeration |G|={len(f)}: {r[0]} != {w}")
    print("  sizes:", [r[0] for r in gots])


def _rejection(rng, gen, ok):
    while True:
        x = gen()
        if ok(x):
            return x


# --------------------------------------------------------------------------
# Certificate generator (exact rational phase-1 simplex)
# --------------------------------------------------------------------------
def farkas_or_point(n, rows):
    """rows = [(coefficient list, rhs in {0,1})], meaning coeff.x >= rhs.
    Returns ('farkas', {row: y>0}) with sum y*coeff = 0, sum y*rhs = 1,
    or ('point', x) satisfying every row."""
    m, ne = len(rows), n + 1
    tab = []
    for r in range(ne):
        line = [Fraction(rows[j][0][r] if r < n else rows[j][1]) for j in range(m)]
        line += [Fraction(int(r == a)) for a in range(ne)]
        line.append(Fraction(int(r == n)))
        tab.append(line)
    basis = [m + a for a in range(ne)]
    cost = [-sum(tab[r][j] for r in range(ne)) for j in range(m + ne + 1)]
    for a in range(ne):
        cost[m + a] += 1
    while True:
        enter = next((j for j in range(m) if cost[j] < 0), None)  # Bland
        if enter is None:
            break
        best = None
        for r in range(ne):
            if tab[r][enter] > 0:
                key = (tab[r][-1] / tab[r][enter], basis[r])
                if best is None or key < best[0]:
                    best = (key, r)
        assert best is not None
        p = best[1]
        piv = tab[p][enter]
        tab[p] = [v / piv for v in tab[p]]
        for r in range(ne):
            f = tab[r][enter]
            if r != p and f != 0:
                tab[r] = [a - f * b for a, b in zip(tab[r], tab[p])]
        f = cost[enter]
        cost = [a - f * b for a, b in zip(cost, tab[p])]
        basis[p] = enter
    if -cost[-1] == 0:
        return "farkas", {basis[r]: tab[r][-1] for r in range(ne)
                          if basis[r] < m and tab[r][-1] > 0}
    duals = [1 - cost[m + a] for a in range(ne)]
    assert duals[n] > 0
    x = [-duals[i] / duals[n] for i in range(n)]
    for coeff, rhs in rows:
        assert sum(c * v for c, v in zip(coeff, x)) >= rhs
    return "point", x


class Counterexample(Exception):
    def __init__(self, x, nonneg):
        super().__init__(f"counterexample with {nonneg} nonnegative k-sums")
        self.x, self.nonneg = x, nonneg


class NoCertificate(Exception):
    pass


def nonneg_count(x, k):
    return sum(1 for c in itertools.combinations(x, k) if sum(c) >= 0)


def unit_vec(n, E, sign):
    v = [0] * n
    for e in E:
        v[e - 1] = sign
    return v


def build_tree(n, k, t, pos=(), neg=(), c_slack=0, f_slack=0, rng=None,
               use_forced=True, budget=None):
    """Tree = ('C',) | ('F', [rows]) | ('B', E, minus_tree, plus_tree).
    Rows are ('M', mult, i) | ('S', mult) | ('P', mult, E) | ('N', mult, E).
    c_slack / f_slack = 1 make a deliberately CHEATING generator that accepts
    |U| >= t-1 in C leaves / forced rows.  use_forced=False never uses forced
    rows, so the tree has to be split down to genuine C leaves."""
    if budget is not None:
        budget[0] -= 1
        if budget[0] < 0:
            raise NoCertificate("node budget exhausted")
    L = lattice(n, k)
    pos, neg = list(pos), list(neg)
    base = L.U_mask(pos)
    if base.bit_count() >= t - c_slack:
        return ("C",)
    forced = [i for i in range(len(L.sets))
              if use_forced and (base | L.down[i]).bit_count() >= t - f_slack]
    forced_set = set(forced)
    minimal = []
    for i in forced:  # keep only shift-minimal forced sets
        E = L.sets[i]
        covers = (E[:j] + (E[j] - 1,) + E[j + 1:] for j in range(k)
                  if E[j] - 1 >= 1 and (j == 0 or E[j] - 1 > E[j - 1]))
        if not any(L.index[c] in forced_set for c in covers):
            minimal.append(E)
    spec = []
    for i in range(1, n):
        v = [0] * n
        v[i - 1], v[i] = 1, -1
        spec.append((("M", i), v, 0))
    spec.append((("S",), [1] * n, 0))
    spec += [(("P", E), unit_vec(n, E, 1), 0) for E in dict.fromkeys(pos)]
    spec += [(("N", E), unit_vec(n, E, -1), 1) for E in dict.fromkeys(neg + minimal)]
    if rng:
        rng.shuffle(spec)
    kind, data = farkas_or_point(n, [(v, r) for _, v, r in spec])
    if kind == "farkas":
        scale = math.lcm(*[y.denominator for y in data.values()])
        ints = {j: int(y * scale) for j, y in data.items()}
        g = math.gcd(*ints.values())
        return ("F", [(spec[j][0][0], v // g, *spec[j][0][1:]) for j, v in sorted(ints.items())])
    x = data
    good = [i for i, E in enumerate(L.sets) if sum(x[e - 1] for e in E) >= 0]
    if len(good) < t:
        raise Counterexample(x, len(good))
    candidates = [i for i in good if not base >> i & 1]
    if not candidates or any(L.sets[i] in neg for i in candidates):
        raise NoCertificate("cheating generator got stuck")
    if rng and rng.random() < 0.5:
        pick = rng.choice(candidates)
    else:
        pick = max(candidates, key=lambda i: (base | L.down[i]).bit_count())
    E = L.sets[pick]
    more = (c_slack, f_slack, rng, use_forced, budget)
    return ("B", E, build_tree(n, k, t, pos, neg + [E], *more),
            build_tree(n, k, t, pos + [E], neg, *more))


def fmt_set(E):
    return " ".join(map(str, E))


def tree_lines(tree):
    if tree[0] in ("C", "D"):
        return [tree[0]]
    if tree[0] == "B":
        return [f"B {fmt_set(tree[1])}"] + tree_lines(tree[2]) + tree_lines(tree[3])
    out = [f"F {len(tree[1])}"]
    for row in tree[1]:
        if row[0] == "M":
            out.append(f"M {row[1]} {row[2]}")
        elif row[0] == "S":
            out.append(f"S {row[1]}")
        else:
            out.append(f"{row[0]} {row[1]} {fmt_set(row[2])}")
    return out


def cert_text(n, k, t, tree, path=()):
    lines = [f"MMSCERT 1 {n} {k} {t}"]
    lines += [f"P {s} {fmt_set(E)}" for s, E in path]
    lines += ["BEGIN"] + tree_lines(tree) + ["END"]
    return "".join(l + "\n" for l in lines)


def split_tree(tree, decide, path=()):
    """Cut a tree into several files; returns [(path, subtree)], the file with
    path `path` last.  Wherever decide(depth) says so, a node below the top of
    a file is replaced by a D leaf and moved into a file of its own."""
    pieces = []

    def walk(node, here, top):
        if not top and node[0] != "D" and decide(len(here)):
            pieces.append((here, walk(node, here, True)))
            return ("D",)
        if node[0] != "B":
            return node
        return ("B", node[1], walk(node[2], here + (("-", node[1]),), False),
                walk(node[3], here + (("+", node[1]),), False))
    root = walk(tree, path, True)
    pieces.append((path, root))
    return pieces


def files_of(n, k, t, pieces):
    return {f"part{i:04d}.cert": cert_text(n, k, t, sub, path)
            for i, (path, sub) in enumerate(pieces)}


def count_nodes(tree, kind):
    here = int(tree[0] == kind)
    if tree[0] == "B":
        return here + count_nodes(tree[2], kind) + count_nodes(tree[3], kind)
    return here


def depth_of(tree):
    return 0 if tree[0] != "B" else 1 + max(depth_of(tree[2]), depth_of(tree[3]))


def replace_leaf(tree, which, new):
    """Replace leaf number `which` (preorder) by new(pos, neg, old_leaf)."""
    counter = itertools.count()

    def walk(node, pos, neg):
        if node[0] == "B":
            return ("B", node[1], walk(node[2], pos, neg + [node[1]]),
                    walk(node[3], pos + [node[1]], neg))
        return new(pos, neg, node) if next(counter) == which else node
    return walk(tree, [], [])


def leaves(tree, pos=(), neg=()):
    if tree[0] == "B":
        yield from leaves(tree[2], pos, neg + (tree[1],))
        yield from leaves(tree[3], pos + (tree[1],), neg)
    else:
        yield list(pos), list(neg), tree


# --------------------------------------------------------------------------
# Naive reference checker, written from the spec (small n only)
# --------------------------------------------------------------------------
def ref_int(s):
    if not re.fullmatch(r"0|[1-9][0-9]*", s):
        raise ValueError("int")
    return int(s)


def ref_check_file(text, n, k, t):
    """Returns (the file's path, the full paths of its D leaves), or raises."""
    L = lattice(n, k)
    if not text or not text.endswith("\n") or any(c != "\n" and not " " <= c <= "~" for c in text):
        raise ValueError("bytes")
    lines = [l.split(" ") for l in text[:-1].split("\n")]
    if any("" in toks for toks in lines):
        raise ValueError("spacing")
    it = iter(lines)

    def kset(toks):
        v = tuple(ref_int(a) for a in toks)
        if len(v) != k or v not in L.index:
            raise ValueError("set")
        return v
    h = next(it)
    if len(h) != 5 or h[:2] != ["MMSCERT", "1"] or [ref_int(a) for a in h[2:]] != [n, k, t]:
        raise ValueError("header")
    path = []
    while True:
        toks = next(it)
        if toks == ["BEGIN"]:
            break
        if toks[0] != "P" or toks[1] not in "+-" or len(toks[1]) != 1:
            raise ValueError("path")
        path.append((toks[1], kset(toks[2:])))

    delegated = []

    def node(pos, neg, edges):
        if len(edges) > 500:
            raise ValueError("deep")
        toks = next(it)
        if toks[0] == "B":
            E = kset(toks[1:])
            node(pos, neg + [E], edges + [("-", E)])
            node(pos + [E], neg, edges + [("+", E)])
        elif toks == ["D"]:
            if not edges:
                raise ValueError("self")
            delegated.append(tuple(path + edges))
        elif toks == ["C"]:
            if L.U(pos) < t:
                raise ValueError("C")
        elif toks[0] == "F" and len(toks) == 2:
            m = ref_int(toks[1])
            if m > 10 ** 6:
                raise ValueError("m")
            total, rhs = [0] * n, 0
            for _ in range(m):
                r = next(it)
                if r[0] not in ("M", "S", "P", "N"):
                    raise ValueError("row")
                mult = ref_int(r[1])
                if not 0 < mult < 2 ** 100:
                    raise ValueError("mult")
                if r[0] == "M":
                    if len(r) != 3 or not 1 <= ref_int(r[2]) < n:
                        raise ValueError("M")
                    i = int(r[2])
                    total[i - 1] += mult
                    total[i] -= mult
                elif r[0] == "S":
                    if len(r) != 2:
                        raise ValueError("S")
                    total = [a + mult for a in total]
                else:
                    E = kset(r[2:])
                    sign = 1
                    if r[0] == "P":
                        if E not in pos:
                            raise ValueError("P")
                    else:
                        sign = -1
                        rhs += mult
                        if E not in neg and L.U(pos + [E]) < t:
                            raise ValueError("N")
                    for e in E:
                        total[e - 1] += sign * mult
            if rhs <= 0 or any(total):
                raise ValueError("farkas")
        else:
            raise ValueError("node")
    node([p for s, p in path if s == "+"], [p for s, p in path if s == "-"], [])
    if next(it) != ["END"] or next(it, None) is not None:
        raise ValueError("end")
    return tuple(path), delegated


def ref_complete(files):
    """files = [(path, [D leaf paths])]; the four rules of the spec.  (A file
    whose whole tree is D has already been rejected by ref_check_file.)"""
    paths = [p for p, _ in files]
    if paths.count(()) != 1 or len(set(paths)) != len(paths):
        return False
    targets = [d for _, ds in files for d in ds]
    if any(d not in paths for d in targets):
        return False
    return all(targets.count(p) == 1 for p in paths if p != ())


def ref_accepts(files, n, k, t):
    try:
        return ref_complete([ref_check_file(text, n, k, t) for _, text in sorted(files.items())])
    except (ValueError, StopIteration, IndexError):
        return False


# --------------------------------------------------------------------------
# Running the checker on a certificate set
# --------------------------------------------------------------------------
def write_dir(files):
    d = tempfile.mkdtemp(dir=TMP)
    for name, text in files.items():
        with open(os.path.join(d, name), "wb") as fh:
            fh.write(text.encode("latin-1"))
    return d


def run_dir(d, n, k, t, extra=()):
    return subprocess.run([CHECK, *extra, d, str(n), str(k), str(t)],
                          capture_output=True, text=True, timeout=120)


def run_set(files, n, k, t, extra=()):
    d = write_dir(files)
    try:
        return run_dir(d, n, k, t, extra)
    finally:
        shutil.rmtree(d)


def verified(r, n, k, t):
    lines = r.stdout.splitlines()
    return r.returncode == 0 and bool(lines) and lines[-1] == f"VERIFIED n={n} k={k} t={t}"


def accept(label, files, n, k, t, extra=()):
    if isinstance(files, str):
        files = {"a.cert": files}
    r = run_set(files, n, k, t, extra)
    expect(verified(r, n, k, t), f"should ACCEPT [{label}]: rc={r.returncode} {r.stderr.strip()}")


def reject(label, files, n, k, t, reason, extra=()):
    if isinstance(files, str):
        files = {"a.cert": files}
    r = run_set(files, n, k, t, extra)
    expect(r.returncode == 1 and "VERIFIED" not in r.stdout,
           f"should REJECT [{label}]: rc={r.returncode} {r.stdout}{r.stderr}")
    expect(re.search(reason, r.stderr) is not None,
           f"wrong reason [{label}]: wanted /{reason}/, got {r.stderr.strip()}")


def hand(n, k, t, *body, path=()):
    lines = [f"MMSCERT 1 {n} {k} {t}", *path, "BEGIN", *body, "END"]
    return "".join(l + "\n" for l in lines)


# --------------------------------------------------------------------------
# Tests of the checker proper
# --------------------------------------------------------------------------
INSTANCES = [(4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2), (6, 3), (7, 3), (8, 3),
             (9, 3), (10, 3), (8, 4), (9, 4), (10, 4), (5, 1), (4, 4), (7, 5)]
CERTS = {}  # (n,k) -> (t_true_minimum, tree, witness)


def make_certificates():
    section("generating certificates and certifying each TRUE minimum")
    for n, k in INSTANCES:
        t, tree, witness = 1, None, None
        while True:
            try:
                tree_t = build_tree(n, k, t)
            except Counterexample as ce:
                witness = ce
                break
            tree, t = tree_t, t + 1
            if t > math.comb(n, k) + 1:
                raise RuntimeError("generator certified more than C(n,k)")
        tmin = t - 1
        # Upper bound, checked from scratch: a valid x with only tmin
        # nonnegative k-sums, so the claim "at least tmin+1" is FALSE.
        x = witness.x
        ok = (all(a >= b for a, b in zip(x, x[1:])) and sum(x) >= 0 and nonneg_count(x, k) == tmin)
        expect(ok, f"witness for n={n} k={k}: {x} has {nonneg_count(x, k)} (tmin={tmin})")
        CERTS[(n, k)] = (tmin, tree, x)
        print(f"  n={n:2d} k={k}: min = {tmin:3d}  B={count_nodes(tree, 'B'):3d} "
              f"C={count_nodes(tree, 'C'):3d} F={count_nodes(tree, 'F'):3d} depth={depth_of(tree)}")


def test_valid():
    section("valid certificate sets are accepted (single file, split files, -j)")
    # hand-built: n=4,k=2,t=3 : S + (-x14) + (-x23) = 0, both forced (|U| = 3)
    accept("hand n=4", hand(4, 2, 3, "F 3", "S 1", "N 1 1 4", "N 1 2 3"), 4, 2, 3)
    # n=6,k=2,t=5 : |U(16)|=5, |U(25)|=7, |U(34)|=6
    accept("hand n=6", hand(6, 2, 5, "F 4", "S 1", "N 1 1 6", "N 1 2 5", "N 1 3 4"), 6, 2, 5)
    # rows may come in any order and be repeated
    accept("hand repeated rows", hand(4, 2, 3, "F 6", "N 1 2 3", "S 1", "N 1 1 4", "N 1 2 3",
                                      "S 1", "N 1 1 4"), 4, 2, 3)
    # trivial k = n: the only n-set has x(E) = sum >= 0
    accept("k=n", hand(3, 3, 1, "F 2", "S 1", "N 1 1 2 3"), 3, 3, 1)
    # a vacuous branch (same set split twice) is sound: no x reaches it
    inner = ["B 1 4",
             "B 1 4", "F 3", "S 1", "N 1 1 4", "N 1 2 3",
             "F 2", "P 1 1 4", "N 1 1 4",
             "F 3", "S 1", "N 1 1 4", "N 1 2 3"]
    accept("vacuous branch", hand(4, 2, 3, *inner), 4, 2, 3)
    accept("C leaf with |U| = t exactly",
           hand(4, 2, 3, "B 2 3", "F 3", "S 1", "N 1 1 4", "N 1 2 3", "C"), 4, 2, 3)

    rng = random.Random(7)
    variants = 0
    for (n, k), (t, tree, _) in CERTS.items():
        accept(f"gen n={n} k={k}", cert_text(n, k, t, tree), n, k, t)
        # any weaker claim is still proved by the same certificate
        if t > 1:
            accept(f"gen weaker n={n} k={k}", cert_text(n, k, t - 1, tree), n, k, t - 1)
        splits = [lambda d: d < 1, lambda d: d < 2, lambda d: d < 3, lambda d: True,
                  lambda d: rng.random() < 0.5, lambda d: rng.random() < 0.7]
        for s, decide in enumerate(splits):
            files = files_of(n, k, t, split_tree(tree, decide))
            names = list(files)
            rng.shuffle(names)  # file names must not matter
            files = {new: files[old] for new, old in zip(sorted(files), names)}
            accept(f"split{s} n={n} k={k}", files, n, k, t, extra=("-j", str(1 + s * 3)))
            expect(ref_accepts(files, n, k, t), f"reference rejects split{s} n={n} k={k}")
            variants += 1
        # randomised generator: other trees for the same claim
        for seed in range(4):
            other = build_tree(n, k, t, rng=random.Random(seed))
            accept(f"random tree {seed} n={n} k={k}", cert_text(n, k, t, other), n, k, t)
            variants += 1
    print(f"  {variants} generated variants")


def test_count_leaves():
    section("trees with many C leaves (generated without forced rows)")
    total_c = sets_made = cheats = 0
    rng = random.Random(31)
    for (n, k), (t, _, _) in CERTS.items():
        for seed in range(6):
            r = None if seed == 0 else random.Random(seed)
            try:
                tree = build_tree(n, k, t, rng=r, use_forced=False, budget=[600])
            except NoCertificate:
                continue
            c = count_nodes(tree, "C")
            if c == 0:
                continue
            total_c += c
            sets_made += 1
            files = files_of(n, k, t, split_tree(tree, lambda d: rng.random() < 0.3))
            accept(f"C-leaf tree n={n} k={k} seed={seed}", files, n, k, t, extra=("-j", "4"))
            expect(ref_accepts(files, n, k, t), f"reference rejects C-leaf tree {n} {k} {seed}")
            # relabelled as the false claim t+1
            reject(f"C-leaf tree relabelled n={n} k={k} seed={seed}", cert_text(n, k, t + 1, tree),
                   n, k, t + 1, r"invalid C leaf|neither a negative literal nor forced")
        # C-rule cheat for the false claim, without forced rows
        for seed in range(6):
            try:
                cheat = build_tree(n, k, t + 1, c_slack=1, rng=random.Random(seed),
                                   use_forced=False, budget=[600])
            except (Counterexample, NoCertificate):
                continue
            if count_nodes(cheat, "C") and t + 1 <= math.comb(n, k):
                reject(f"C cheat, no forced rows, n={n} k={k}", cert_text(n, k, t + 1, cheat),
                       n, k, t + 1, rf"invalid C leaf: \|U\(Pos\)\| = {t} < t = {t + 1}")
                cheats += 1
    expect(total_c > 50, f"only {total_c} C leaves exercised")
    print(f"  {sets_made} valid certificate sets with {total_c} C leaves accepted;"
          f" {cheats} C-rule cheats rejected")


def test_false_claims():
    section("FALSE claims (t = true minimum + 1) are rejected")
    reasons = r"invalid C leaf|neither a negative literal nor forced|coefficient"
    for (n, k), (t, tree, _) in CERTS.items():
        # the t-certificate relabelled as a (t+1)-certificate
        r = r"neither a negative literal nor forced|invalid C leaf"
        reject(f"relabelled n={n} k={k}", cert_text(n, k, t + 1, tree), n, k, t + 1, r)
        # header untouched but command line says t+1
        reject(f"cli t+1 n={n} k={k}", cert_text(n, k, t, tree), n, k, t + 1,
               r"header mismatch: t = ")
        for decide in (lambda d: d < 2, lambda d: True):
            reject(f"relabelled split n={n} k={k}", files_of(n, k, t + 1, split_tree(tree, decide)),
                   n, k, t + 1, r)
    section("cheating generators (off-by-one in the C rule / forced rule) are caught")
    made = {"count": 0, "forced": 0, "both": 0}
    union_boundary = 0
    for (n, k), (tmin, _, _) in CERTS.items():
        t = tmin + 1
        if t > math.comb(n, k):
            continue
        for mode, cs, fs in [("count", 1, 0), ("forced", 0, 1), ("both", 1, 1)]:
            for seed in [None, 1, 2, 3, 4, 5]:
                try:
                    cheat = build_tree(n, k, t, c_slack=cs, f_slack=fs,
                                       rng=None if seed is None else random.Random(seed))
                except (Counterexample, NoCertificate):
                    continue
                made[mode] += 1
                want = {"count": rf"invalid C leaf: \|U\(Pos\)\| = {t - 1} < t = {t}",
                        "forced": rf"neither .* = {t - 1} < t = {t}",
                        "both": rf"= {t - 1} < t = {t}"}[mode]
                reject(f"cheat {mode} n={n} k={k} seed={seed}", cert_text(n, k, t, cheat),
                       n, k, t, want)
                L = lattice(n, k)
                for pos, neg, leaf in leaves(cheat):
                    if leaf[0] == "F":
                        union_boundary += sum(
                            1 for row in leaf[1] if row[0] == "N" and row[2] not in neg
                            and L.U([row[2]]) < t - 1 and L.U(pos + [row[2]]) == t - 1)
    print(f"  cheating certificates produced and rejected: {made}; "
          f"{union_boundary} boundary rows needing Pos")
    expect(made["forced"] + made["count"] + made["both"] > 10, "too few cheating certificates")
    section("claims above C(n,k) cannot be certified")
    for (n, k), (_, tree, _) in CERTS.items():
        t = math.comb(n, k) + 1
        reject(f"t>C n={n} k={k}", cert_text(n, k, t, tree), n, k, t, reasons)


def test_forced_boundary():
    section("forced-set boundary: |U| = t accepted, |U| = t-1 rejected")
    # exactly one of the three N rows is at the boundary (|U(16)| = 5)
    body = ["F 4", "S 1", "N 1 2 5", "N 1 3 4", "N 1 1 6"]
    accept("single forced |U|=t", hand(6, 2, 5, *body), 6, 2, 5)
    reject("single forced |U|=t-1", hand(6, 2, 6, *body), 6, 2, 6,
           r":7: N row on \{1 6\} .* = 5 < t = 6")
    reject("n=4 boundary", hand(4, 2, 4, "F 3", "S 1", "N 1 1 4", "N 1 2 3"), 4, 2, 4,
           r"= 3 < t = 4")
    # forced only thanks to Pos.  n=6, t=5: |U(15)| = 4.  With x23 >= 0 on the
    # path |U({15,23})| = 5; with x13 >= 0 it stays 4.  Complete trees differ
    # only in the split set.
    leaf = ("F", [("S", 1), ("N", 1, (1, 5)), ("N", 1, (2, 6)), ("N", 1, (3, 4))])
    L = lattice(6, 2)
    expect(L.U([(1, 5)]) == 4 and L.U([(1, 5), (2, 3)]) == 5 and L.U([(1, 5), (1, 3)]) == 4,
           "boundary premises")
    for A, good in [((2, 3), True), ((1, 3), False)]:
        minus = build_tree(6, 2, 5, neg=[A])
        text = cert_text(6, 2, 5, ("B", A, minus, leaf))
        if good:
            accept("forced via Pos, |U| = t", text, 6, 2, 5)
        else:
            reject("forced via Pos, |U| = t-1", text, 6, 2, 5,
                   r"N row on \{1 5\} .* = 4 < t = 5")
    # the same with the leaf moved into a delegated file, so that the positive
    # literal reaches it through that file's P line
    for A, good in [((2, 3), True), ((1, 3), False)]:
        files = {"root.cert": cert_text(6, 2, 5, ("B", A, build_tree(6, 2, 5, neg=[A]), ("D",))),
                 "child.cert": cert_text(6, 2, 5, leaf, path=[("+", A)])}
        if good:
            accept("P-line twin, |U| = t", files, 6, 2, 5)
        else:
            reject("P-line twin, |U| = t-1", files, 6, 2, 5, r"child\.cert:\d+: N row .* = 4 < t = 5")
    # a NEGATIVE P line must not count towards Pos
    reject("negative path literal is not in Pos",
           cert_text(6, 2, 5, leaf, path=[("-", (2, 3))]), 6, 2, 5, r"= 4 < t = 5")
    # C leaf boundary
    accept("C with |U|=t", hand(4, 2, 3, "B 2 3", "F 3", "S 1", "N 1 1 4", "N 1 2 3", "C"),
           4, 2, 3)
    reject("C with |U|=t-1", hand(4, 2, 3, "B 1 3", "F 3", "S 1", "N 1 1 4", "N 1 2 3", "C"),
           4, 2, 3, r"invalid C leaf: \|U\(Pos\)\| = 2 < t = 3")
    reject("C at the root", hand(4, 2, 1, "C"), 4, 2, 1, r"\|U\(Pos\)\| = 0 < t = 1")


def test_full_size():
    section("certificate level at full size: n=39, k=8")
    n, k = 39, 8
    big = math.comb(38, 7)
    E = (1,) + tuple(range(33, 40))
    expect(U_single(E) == big, "premise: |U({1,33..39})| = C(38,7)")
    leaf = hand(n, k, big, "F 1", "N 1 " + fmt_set(E))
    reject("forced passes at |U| = C(38,7) = t; only the algebra fails", leaf, n, k, big,
           r"weighted coefficient of x_1 is not zero")
    reject("not forced at t = C(38,7)+1", hand(n, k, big + 1, "F 1", "N 1 " + fmt_set(E)),
           n, k, big + 1, rf"= {big} < t = {big + 1}")

    # VALID single leaves: the 39 rotations of an 8-set cover every coordinate
    # 8 times, so  8*S + sum of the 39 N rows  is the zero vector.
    def rotations(base):
        sets = [tuple(sorted((i + b) % n + 1 for b in base)) for i in range(n)]
        return sorted(sets, key=U_single)

    def rot_leaf(t, sets, path=()):
        rows = ["N 1 " + fmt_set(s) for s in sets] + ["S 8"]
        return hand(n, k, t, f"F {len(rows)}", *rows, path=path)
    for name, base in [("intervals", range(8)), ("step 5", range(0, 40, 5))]:
        sets = rotations(base)
        tstar = U_single(sets[0])
        accept(f"{name}: t = {tstar}", rot_leaf(tstar, sets), n, k, tstar)
        reject(f"{name}: t = {tstar + 1}", rot_leaf(tstar + 1, sets), n, k, tstar + 1,
               rf"= {tstar} < t = {tstar + 1}")
        print(f"  {name}: valid leaf proves t = {tstar}, rejected at t+1")

    # forced only through Pos at full size
    sets = rotations(range(0, 40, 5))
    E0, second = sets[0], U_single(sets[1])
    found = 0
    for up, down in itertools.permutations(range(8), 2):
        A = list(E0)
        A[up] += 1
        A[down] -= 1
        if not (all(a < b for a, b in zip(A, A[1:])) and A[0] >= 1 and A[-1] <= n):
            continue
        A = tuple(A)
        t = U_inclusion_exclusion([A, E0])
        if not U_single(E0) < t < second:
            continue
        path = ["P + " + fmt_set(A)]
        reject("union-forced at |U| = t (only completeness left)", rot_leaf(t, sets, path),
               n, k, t, r"completeness: there is no root file")
        reject("union-forced at |U| = t-1", rot_leaf(t + 1, sets, path), n, k, t + 1,
               rf":5: N row on .* = {t} < t = {t + 1}")
        found += 1
    expect(found >= 3, f"only {found} full-size union boundary cases")
    print(f"  {found} full-size union-forced boundary pairs")


def test_literal_scope():
    section("literal scope: P/N rows may use only literals of their own path")
    n, k, t = 10, 4, CERTS[(10, 4)][0]
    # F[P X; N X] is algebraically perfect, so ONLY the path rules can reject it.
    A, B = (3, 4, 5, 6), (1, 2, 3, 10)  # arbitrary; |U({A,B})| is below t
    L = lattice(n, k)
    expect(L.U([A, B]) < t, "scope premises")

    def trap(X, p_first=True):
        rows = [("P", 1, X), ("N", 1, X)]
        return ("F", rows if p_first else rows[::-1])
    NOTP, NOTF = r"not a positive literal", r"neither a negative literal nor forced"

    def one(label, tree, reason, path=()):
        reject(label, cert_text(n, k, t, tree, path), n, k, t, reason)
    one("P row in the x<0 child", ("B", A, trap(A), trap(A)), NOTP)
    one("N row in the x<0 child is fine, P is not", ("B", A, trap(A, False), trap(A)), NOTP)
    one("root: no literals at all (P)", trap(A), NOTP)
    one("root: no literals at all (N)", trap(A, False), NOTF)
    # contradictory (vacuous) paths are the positive control for the trap
    contradictory = [("+", A), ("-", A)]
    one("trap is fine under +A,-A (only completeness fails)", trap(A), r"completeness",
        path=contradictory)
    one("N after P line +A", trap(A), NOTF, path=[("+", A)])
    one("P after P line -A", trap(A), NOTP, path=[("-", A)])

    # A valid certificate; then leaves are swapped for traps using literals
    # that belong to a sibling / cousin / already-closed subtree.
    tree = CERTS[(n, k)][1]
    all_leaves = list(leaves(tree))
    all_sets = sorted({E for p, q, _ in all_leaves for E in p + q})
    tried = positive_controls = 0
    for idx, (pos, neg, _) in enumerate(all_leaves):
        for X in all_sets + [A, B]:
            if X not in pos:
                bad = replace_leaf(tree, idx, lambda p, q, old: trap(X))
                reject(f"leaf {idx}: foreign P {X}", cert_text(n, k, t, bad), n, k, t, NOTP)
                tried += 1
            if X not in neg and L.U(pos + [X]) < t:
                bad = replace_leaf(tree, idx, lambda p, q, old: trap(X, False))
                # N X first -> forced test; if it were skipped, P X might pass
                reject(f"leaf {idx}: foreign N {X}", cert_text(n, k, t, bad), n, k, t, NOTF)
                tried += 1
            if X in pos and (X in neg or L.U(pos + [X]) >= t):
                good = replace_leaf(tree, idx, lambda p, q, old: trap(X))
                accept(f"leaf {idx}: legitimate trap {X}", cert_text(n, k, t, good), n, k, t)
                positive_controls += 1
    # nested duplicate: after closing the inner B on A, A is still a literal of
    # the outer node (positive control that popping removes only one copy)
    t4 = hand(4, 2, 3,
              "B 1 4",
              "B 1 4",
              "F 3", "S 1", "N 1 1 4", "N 1 2 3",
              "F 2", "P 1 1 4", "N 1 1 4",
              "B 1 4",
              "F 2", "P 1 1 4", "N 1 1 4",
              "F 3", "S 1", "N 1 1 4", "N 1 2 3")
    accept("nested duplicate splits", t4, 4, 2, 3)
    expect(tried > 500 and len(all_leaves) > 20, "scope test is too small to mean anything")
    print(f"  {len(all_leaves)} leaves: {tried} foreign-literal traps run"
          f" ({positive_controls} contradictory-path controls arose)")


def test_caches():
    section("state carried along the walk: nothing may leak out of the subtree it belongs to")
    n, k, t = 6, 2, 5
    L = lattice(n, k)
    E, A, C, low, sup, E4 = (1, 5), (2, 3), (1, 3), (1, 2), (2, 4), (1, 4)
    expect(L.U([E]) == 4 and L.U([A, E]) == 5 and L.U([C, E]) == 4 and below(low, A)
           and below(C, A) and below(A, sup) and L.U([sup]) == 5 and L.U([A, E4]) == 4
           and L.U([sup, E4]) == 5, "cache premises")
    leaf15 = ("F", [("S", 1), ("N", 1, E), ("N", 1, (2, 6)), ("N", 1, (3, 4))])
    leaf14 = ("F", [("S", 1), ("N", 1, E4), ("N", 1, (2, 5)), ("N", 1, (3, 6))])
    # x12 < 0 <= x23 is impossible:  -x12 + x23 + (x1 - x2) + (x2 - x3) = 0
    contra = ("F", [("N", 1, low), ("P", 1, A), ("M", 1, 1), ("M", 1, 2)])
    gen = lambda pos=(), neg=(): build_tree(n, k, t, pos=pos, neg=neg)
    LEAK = r"N row on \{1 5\} .* = 4 < t = 5"

    def run(label, tree, reason=None):
        text = cert_text(n, k, t, tree)
        expect(ref_accepts({"a": text}, n, k, t) == (reason is None), f"reference disagrees: {label}")
        if reason is None:
            accept(label, text, n, k, t)
        else:
            reject(label, text, n, k, t, reason)

    # E is verified as forced under +A.  It must be forgotten on the way out.
    inner = ("B", A, gen(neg=[C, A]), leaf15)
    run("control: sibling proved properly", ("B", C, inner, gen(pos=[C])))
    run("forced cache must not reach a sibling branch", ("B", C, inner, leaf15), LEAK)
    run("forced cache must not reach the x<0 sibling of the same B",
        ("B", C, ("B", A, ("B", low, leaf15, gen(pos=[low], neg=[C, A])), leaf15), gen(pos=[C])), LEAK)
    run("nor after backing out several levels",
        ("B", C, ("B", (1, 4), ("B", (1, 6), inner, gen(pos=[(1, 6)], neg=[C, (1, 4)])),
                  gen(pos=[(1, 4)], neg=[C])), leaf15), LEAK)
    # verified while a literal that does not change U(Pos) was on top
    for covered in (low, A):  # a smaller set, and the same literal again
        mid = ("B", A, gen(neg=[C, A]),
               ("B", covered, gen(pos=[A], neg=[C, covered]), leaf15))
        run(f"verified above a covered literal {covered}, sibling control", ("B", C, mid, gen(pos=[C])))
        run(f"verified above a covered literal {covered}, must not survive",
            ("B", C, mid, leaf15), LEAK)
    # undo of the antichain: +sup dominates (removes) A; after it is popped, A
    # must be back and sup must be gone
    def undo(last):
        return ("B", A, gen(neg=[A]), ("B", low, ("B", sup, contra, ("C",)), last))
    run("undo restores the removed maximal member", undo(leaf15))
    run("undo removes the added maximal member", undo(leaf14), r"N row on \{1 4\} .* = 4 < t = 5")
    # the same with several members removed at once
    many = ("B", (1, 3), gen(neg=[(1, 3)]), ("B", A, gen(pos=[(1, 3)], neg=[A]),
            ("B", sup, gen(pos=[(1, 3), A], neg=[sup]), ("C",))))
    run("nested undo control", many)
    # |U(Pos)| is cached per layer
    proof = ["F 3", "S 1", "N 1 1 4", "N 1 2 3"]
    accept("size control", hand(4, 2, 3, "B 1 3", "B 2 3", *proof, "C", *proof), 4, 2, 3)
    reject("cached |U(Pos)| must not outlive its layer",
           hand(4, 2, 3, "B 1 3", "B 2 3", *proof, "C", "C"), 4, 2, 3,
           r"invalid C leaf: \|U\(Pos\)\| = 2 < t = 3")
    # B 12 is covered by +13, so after the inner layer (+23) is popped the C
    # leaf below +12 reads the PARENT layer: it must not see the child's value.
    reject("cached |U(Pos)| must not leak into the parent layer",
           hand(4, 2, 3, "B 1 3", *proof, "B 1 2", "B 2 3", *proof, "C", "C"), 4, 2, 3,
           r":\d+: invalid C leaf: \|U\(Pos\)\| = 2 < t = 3")
    accept("parent-layer control",
           hand(4, 2, 3, "B 1 3", *proof, "B 1 2", "B 2 3", *proof, "C", *proof), 4, 2, 3)
    accept("cached |U(Pos)| is recomputed after a push",
           hand(4, 2, 3, "B 1 3", *proof, "B 1 3", *proof, "B 2 3", *proof, "C"), 4, 2, 3)
    # nothing is carried from one file to the next (one thread, sorted order)
    files = {"a_root": cert_text(n, k, t, ("B", C, inner, ("D",))),
             "b_child": cert_text(n, k, t, leaf15, path=[("+", C)])}
    reject("nothing carries over between files", files, n, k, t, r"b_child:\d+: " + LEAK)

    section("differential: deep trees with 'bait' rows that were only forced in an EARLIER branch")
    rng = random.Random(2024)

    def partitions(items, size):
        if not items:
            yield []
            return
        for rest in itertools.combinations(items[1:], size - 1):
            blockk = (items[0],) + rest
            for p in partitions([x for x in items if x not in blockk], size):
                yield [blockk] + p
    configs = [(6, 2, 5), (6, 2, 4), (8, 2, 7), (6, 3, 10), (6, 3, 7), (9, 3, 20), (9, 3, 28)]
    parts = {(a, b): list(partitions(list(range(1, a + 1)), b)) for a, b, _ in configs}
    jobs, planted = [], 0
    for _ in range(5000):
        n, k, t = rng.choice(configs)
        L = lattice(n, k)
        small = [S for S in L.sets if L.U([S]) < t]
        pool = rng.sample(small, min(len(small), rng.randint(3, 7)))
        pool += rng.sample(L.sets, rng.randint(0, 2))
        seen, bait_after, used = set(), rng.choice([0, 1, 2, 4, 10 ** 9, 10 ** 9]), [False]
        leaves_made = [0]

        def make(pos, neg, depth):
            if depth < 3 or (depth < 9 and rng.random() < 0.55):
                return split(pos, neg, depth)
            base = L.U_mask(pos)
            forced = lambda S: S in neg or (base | L.down[L.index[S]]).bit_count() >= t
            sample = parts[n, k] if len(parts[n, k]) <= 40 else rng.sample(parts[n, k], 40)
            valid = [p for p in sample if all(map(forced, p))]
            leaves_made[0] += 1
            if not used[0] and leaves_made[0] > bait_after:
                bait = [p for p in sample if p not in valid and all(S in seen or S in neg for S in p)]
                if bait:
                    used[0] = True
                    return leaf_of(rng.choice(bait), k)
            if valid and (base.bit_count() < t or rng.random() < 0.5):
                p = rng.choice(valid)
                seen.update(S for S in p if S not in neg)
                return leaf_of(p, k)
            if base.bit_count() >= t:
                return ("C",)
            if depth < 14:
                return split(pos, neg, depth)
            return leaf_of(rng.choice(sample), k)

        def split(pos, neg, depth):
            S = rng.choice(pool)
            return ("B", S, make(pos, neg + [S], depth + 1), make(pos + [S], neg, depth + 1))

        def leaf_of(p, k):
            rows = [("N", 1, S) for S in p] + [("S", 1)]
            rng.shuffle(rows)
            return ("F", rows)
        tree = make([], [], 0)
        planted += used[0]
        if rng.random() < 0.25:
            files = files_of(n, k, t, split_tree(tree, lambda d: rng.random() < 0.2))
        else:
            files = {"a.cert": cert_text(n, k, t, tree)}
        jobs.append((files, n, k, t))
    want = [ref_accepts(f, a, b, c) for f, a, b, c in jobs]
    with ThreadPoolExecutor(max_workers=8) as pool_:
        runs = list(pool_.map(lambda j: run_set(j[0], *j[1:]), jobs))
    for (f, a, b, c), w, r in zip(jobs, want, runs):
        expect(verified(r, a, b, c) == w and r.returncode in (0, 1),
               f"cache differential (ref={w}) n={a} k={b} t={c}: {f} {r.stderr}")
    expect(sum(want) > 300 and len(want) - sum(want) > 300 and planted > 300, "cache differential too weak")
    print(f"  {len(jobs)} trees ({planted} with a bait leaf): {sum(want)} accepted, "
          f"{len(want) - sum(want)} rejected, all equal to the reference")


def test_streaming():
    section("streaming reader: lines straddling the buffer boundaries, long lines")
    BUF = 1 << 18

    def triples(count, seed):
        r = random.Random(seed)
        rows = []
        for _ in range(count):
            m = r.randrange(1, 10 ** r.randint(1, 30))
            rows += [f"S {m}", f"N {m} 1 4", f"N {m} 2 3"]
        return rows
    for seed in range(25):
        rows = triples(random.Random(1000 + seed).randint(3000, 12000), seed)
        accept(f"multi-buffer leaf {seed}", hand(4, 2, 3, f"F {len(rows)}", *rows), 4, 2, 3)
    rows = triples(20000, 1)
    text = hand(4, 2, 3, f"F {len(rows)}", *rows)
    boundaries = [i * BUF for i in range(1, len(text) // BUF + 1)]
    expect(len(boundaries) >= 3, "file too small for the boundary test")
    done = 0
    for b in boundaries:
        for delta in range(-3, 4):
            at = b + delta
            line = text.count("\n", 0, at) + 1
            reject(f"CR at byte {at}", text[:at] + "\r" + text[at + 1:], 4, 2, 3,
                   rf":{line}: illegal byte")
            why = "unexpected end of file" if text[at - 1] == "\n" else r"does not end with a newline"
            reject(f"cut at byte {at}", text[:at], 4, 2, 3, why)
            done += 2
    print(f"  {len(boundaries)} boundaries, {done} defects placed on them, line numbers correct")
    reject("line of exactly 4096 bytes is read", "x" * 4096 + "\n", 4, 2, 3, r"wrong number of tokens")
    reject("line of 4097 bytes", "x" * 4097 + "\n", 4, 2, 3, r":1: line too long")
    reject("unterminated 4096 bytes", "x" * 4096, 4, 2, 3, r"does not end with a newline")
    reject("10 MB without a newline", "x" * 10_000_000, 4, 2, 3, r":1: line too long")
    reject("long line deep inside", text.replace(rows[-1], "S " + "1" * 5000), 4, 2, 3, r"line too long")

    section("streaming: memory stays small while checking a ~150 MB file")
    m = str(2 ** 99 + 12345)
    body = [f"S {m}", f"N {m} 1 4", f"N {m} 2 3"] * 20
    leaf = "F 60\n" + "".join(r + "\n" for r in body)
    parts = []

    def balanced(depth):
        if depth == 0:
            parts.append(leaf)
            return
        parts.append("B 1 2\n")
        balanced(depth - 1)
        balanced(depth - 1)
    balanced(16)
    d = write_dir({"big.cert": "MMSCERT 1 4 2 3\nBEGIN\n" + "".join(parts) + "END\n"})
    size = os.path.getsize(os.path.join(d, "big.cert"))
    parts.clear()
    if sys.platform == "darwin" and os.path.exists("/usr/bin/time"):
        r = subprocess.run(["/usr/bin/time", "-l", CHECK, d, "4", "2", "3"], capture_output=True, text=True)
        peak = int(re.search(r"(\d+)\s+maximum resident set size", r.stderr).group(1))
        expect(verified(r, 4, 2, 3), f"big file: {r.stderr[:500]}")
        expect(size > 100e6 and peak < 32e6, f"peak memory {peak} for a file of {size} bytes")
        print(f"  file {size / 1e6:.0f} MB, peak resident memory {peak / 1e6:.1f} MB")
    else:
        expect(verified(run_dir(d, 4, 2, 3), 4, 2, 3), "big file")
        print("  (memory measurement needs macOS /usr/bin/time -l; skipped)")
    shutil.rmtree(d)


def swap_variants(tree):
    if tree[0] != "B":
        return
    yield ("B", tree[1], tree[3], tree[2])
    for sub in swap_variants(tree[2]):
        yield ("B", tree[1], sub, tree[3])
    for sub in swap_variants(tree[3]):
        yield ("B", tree[1], tree[2], sub)


def test_swapped_children():
    section("swapped child order")
    # hand-built: x(23) >= 0 child is a C leaf, so after a swap the C leaf sits
    # under x(23) < 0, where Pos is empty
    good = hand(4, 2, 3, "B 2 3", "F 3", "S 1", "N 1 1 4", "N 1 2 3", "C")
    bad = hand(4, 2, 3, "B 2 3", "C", "F 3", "S 1", "N 1 1 4", "N 1 2 3")
    accept("unswapped", good, 4, 2, 3)
    reject("swapped", bad, 4, 2, 3, r"invalid C leaf: \|U\(Pos\)\| = 0 < t = 3")
    rejected = accepted = 0
    for (n, k), (t, tree, _) in CERTS.items():
        for v in swap_variants(tree):
            files = {"a.cert": cert_text(n, k, t, v)}
            want = ref_accepts(files, n, k, t)
            got = verified(run_set(files, n, k, t), n, k, t)
            expect(want == got, f"swap verdict differs from reference n={n} k={k}")
            rejected += not got
            accepted += got
    print(f"  {rejected} swapped trees rejected, {accepted} remain valid (same verdict as reference)")
    expect(rejected > 20, "too few swaps were invalid to be a meaningful test")


def test_multipliers():
    section("multipliers: wrong values, formats, size limit, wrap-around")
    def n4(a="1", b="1", c="1"):
        return hand(4, 2, 3, "F 3", f"S {a}", f"N {b} 1 4", f"N {c} 2 3")
    top = 2 ** 100 - 1
    accept("all = 2^100-1", n4(str(top), str(top), str(top)), 4, 2, 3)
    accept("all = 2^99", n4(*[str(2 ** 99)] * 3), 4, 2, 3)
    BAD = r"multiplier is not a positive integer below 2\^100"
    for m in ["0", "-1", "+1", "01", "1.0", "1e3", "0x1", "one", "1_000", "1,0",
              str(2 ** 100), str(2 ** 100 + 1), str(2 ** 127), str(2 ** 128), str(2 ** 128 + 1),
              str(2 ** 256 + 1), "9" * 4000]:
        reject(f"multiplier {m[:30]}", n4(m, "1", "1"), 4, 2, 3, BAD)
        reject(f"multiplier {m[:30]} (N)", n4("1", "1", m), 4, 2, 3, BAD)
    reject("all = 2^100", n4(*[str(2 ** 100)] * 3), 4, 2, 3, BAD)
    reject("all = 2^128+1", n4(*[str(2 ** 128 + 1)] * 3), 4, 2, 3, BAD)
    NZ = r"weighted coefficient of x_\d+ is not zero"
    for w in (2 ** 31, 2 ** 32, 2 ** 63, 2 ** 64, 2 ** 96):
        reject(f"1 + {w} would cancel modulo {w}", n4(str(w + 1)), 4, 2, 3, NZ)
    # every coordinate sum is exactly 2^64: zero in 64-bit arithmetic
    reject("sum = 2^64 in all coordinates",
           hand(4, 2, 3, "F 4", "S 1", "N 1 1 4", "N 1 2 3", f"S {2 ** 64}"), 4, 2, 3, NZ)
    # many maximal rows: exact accumulation far beyond 64 bits
    rows = ["S " + str(top)] * 2000 + [f"N {top} 1 4"] * 2000 + [f"N {top} 2 3"] * 2000
    accept("6000 rows of 2^100-1", hand(4, 2, 3, "F 6000", *rows), 4, 2, 3)
    reject("6000 big rows, one off by one",
           hand(4, 2, 3, "F 6000", f"S {top - 1}", *rows[1:]), 4, 2, 3, NZ)
    for bad in ["1000001", "99999999999999999999999999", "-1", "03", "+3", "x"]:
        reject(f"row count {bad}", hand(4, 2, 3, f"F {bad}", "S 1"), 4, 2, 3,
               r"bad or too large row count")
    NO_N = r"right-hand side sum is not positive"
    reject("F 0", hand(4, 2, 3, "F 0"), 4, 2, 3, NO_N)
    reject("only M/S rows, zero combination impossible", hand(4, 2, 3, "F 1", "S 1"), 4, 2, 3, NO_N)
    reject("M rows only", hand(4, 2, 3, "F 3", "M 1 1", "M 1 2", "M 1 3"), 4, 2, 3, NO_N)
    # P - P cancellation with no N row proves nothing
    reject("zero combination without N",
           hand(4, 2, 3, "B 1 4", "F 3", "S 1", "N 1 1 4", "N 1 2 3", "F 1", "M 1 1"),
           4, 2, 3, NO_N)
    for i in ["0", "4", "5", "-1", "01", "65"]:
        reject(f"M index {i}", hand(4, 2, 3, "F 1", f"M 1 {i}"), 4, 2, 3, r"M row index")
    reject("M row when n=1", hand(1, 1, 1, "F 1", "M 1 1"), 1, 1, 1, r"M row index")

    section("a weighted sum that is nonzero in exactly ONE coordinate, each coordinate in turn")
    # k = 1, t = 1:  S + sum_i N{i}  = 0.  Leaving out N{i} leaves +1 at x_i only.
    for n in (2, 5, 39, 64):
        full = ["S 1"] + [f"N 1 {i}" for i in range(1, n + 1)]
        accept(f"k=1 full n={n}", hand(n, 1, 1, f"F {n + 1}", *full), n, 1, 1)
        for i in range(1, n + 1):
            rows = [r for r in full if r != f"N 1 {i}"]
            reject(f"only x_{i} nonzero, n={n}", hand(n, 1, 1, f"F {n}", *rows), n, 1, 1,
                   rf"weighted coefficient of x_{i} is not zero")

    section("every single multiplier changed by +1 / -1 / x2 in generated certificates")
    done = 0
    for (n, k), (t, tree, _) in CERTS.items():
        for idx, (_, _, leaf) in enumerate(leaves(tree)):
            if leaf[0] != "F":
                continue
            for r, row in enumerate(leaf[1]):
                if done >= 900 or (done + r) % 3 != 0 and (n, k) in [(10, 3), (9, 3), (10, 4)]:
                    continue
                for newm in (row[1] + 1, row[1] * 2, row[1] - 1):
                    if newm == 0:
                        continue
                    rows = list(leaf[1])
                    rows[r] = (row[0], newm, *row[2:])
                    bad = replace_leaf(tree, idx, lambda p, q, old: ("F", rows))
                    reject(f"mult n={n} k={k} leaf {idx} row {r}", cert_text(n, k, t, bad),
                           n, k, t, NZ)
                    done += 1
            if done % 400 > 380:
                break
    print(f"  {done} perturbed multipliers rejected")


def test_file_format():
    section("truncation: EVERY proper prefix of a certificate is rejected")
    pick = next(v for (a, b), v in CERTS.items() if count_nodes(v[1], "B") >= 3
                and len(cert_text(a, b, v[0], v[1])) < 1500)
    (pn, pk) = next(key for key, v in CERTS.items() if v is pick)
    A = (2, 3)
    delegated = {"a.cert": cert_text(6, 2, 5, build_tree(6, 2, 5, neg=[A]), path=[("-", A)]),
                 "b.cert": cert_text(6, 2, 5, build_tree(6, 2, 5, pos=[A]), path=[("+", A)]),
                 "r.cert": cert_text(6, 2, 5, ("B", A, ("D",), ("D",)))}
    samples = [(4, 2, 3, {"a.cert": hand(4, 2, 3, "F 3", "S 1", "N 1 1 4", "N 1 2 3")}, "a.cert"),
               (pn, pk, pick[0], {"a.cert": cert_text(pn, pk, pick[0], pick[1])}, "a.cert"),
               (6, 2, 5, delegated, "a.cert"), (6, 2, 5, delegated, "r.cert")]
    total = 0
    for a, b, c, files, victim in samples:
        d = write_dir(files)
        text = files[victim]
        for cut in range(len(text) + 1):
            with open(os.path.join(d, victim), "w") as fh:
                fh.write(text[:cut])
            r = run_dir(d, a, b, c)
            if cut == len(text):
                expect(verified(r, a, b, c), f"full file must verify: {r.stderr}")
            else:
                expect(r.returncode == 1 and "VERIFIED" not in r.stdout,
                       f"truncation at byte {cut} of {len(text)} accepted")
            total += 1
        shutil.rmtree(d)
    print(f"  {total - len(samples)} truncated variants rejected")

    section("trailing garbage, illegal bytes, spacing")
    good = hand(4, 2, 3, "F 3", "S 1", "N 1 1 4", "N 1 2 3")
    accept("control", good, 4, 2, 3)
    for label, extra in [("letter", "X\n"), ("blank line", "\n"), ("second END", "END\n"),
                         ("whole file twice", good), ("extra node", "C\n")]:
        reject(f"trailing {label}", good + extra, 4, 2, 3, r"trailing data after END")
    reject("trailing no newline", good + "X", 4, 2, 3, r"does not end with a newline")
    reject("trailing space", good + " ", 4, 2, 3, r"does not end with a newline")
    reject("trailing NUL", good + "\0", 4, 2, 3, r"does not end with a newline")
    reject("trailing NUL line", good + "\0\n", 4, 2, 3, r"illegal byte")
    reject("CRLF", good.replace("\n", "\r\n"), 4, 2, 3, r"illegal byte")
    reject("tab", good.replace("S 1", "S\t1"), 4, 2, 3, r"illegal byte")
    reject("non-ASCII", good.replace("S 1", "S 1\xc2\xa0"), 4, 2, 3, r"illegal byte")
    reject("BOM", "\xef\xbb\xbf" + good, 4, 2, 3, r"illegal byte")
    reject("double space", good.replace("S 1", "S  1"), 4, 2, 3, r"blank line or bad spacing")
    reject("leading space", good.replace("S 1", " S 1"), 4, 2, 3, r"blank line or bad spacing")
    reject("space at EOL", good.replace("S 1", "S 1 "), 4, 2, 3, r"blank line or bad spacing")
    reject("blank line inside", good.replace("S 1\n", "S 1\n\n"), 4, 2, 3, r"bad spacing")
    reject("comment", good.replace("S 1", "S 1 # sum"), 4, 2, 3, r"wrong number of tokens")
    reject("empty file", "", 4, 2, 3, r"empty file")
    reject("newline only", "\n", 4, 2, 3, r"bad spacing")
    reject("a million spaces", "x" + " y" * 500000 + "\n", 4, 2, 3, r":1: line too long")
    reject("too many tokens", "x" + " y" * 100 + "\n", 4, 2, 3, r"too many tokens")
    reject("extra node before END", good.replace("END", "C\nEND"), 4, 2, 3, r"expected the line END")
    reject("END with token", good.replace("END", "END 1"), 4, 2, 3, r"expected the line END")
    reject("no BEGIN", good.replace("BEGIN\n", ""), 4, 2, 3, r"expected a P line or BEGIN")
    reject("BEGIN twice", good.replace("BEGIN\n", "BEGIN\nBEGIN\n"), 4, 2, 3, r"unknown tree node")
    reject("row count too small", good.replace("F 3", "F 2"), 4, 2, 3,
           r"weighted coefficient|right-hand side")
    reject("row count too big", good.replace("F 3", "F 4"), 4, 2, 3, r"unknown row type 'END'")
    reject("B with one child", hand(4, 2, 3, "B 2 3", "F 3", "S 1", "N 1 1 4", "N 1 2 3"),
           4, 2, 3, r"unknown tree node 'END'")
    for token in ["Q", "c", "b 1 4", "f 3", "X 1"]:
        reject(f"unknown node {token}", hand(4, 2, 3, token), 4, 2, 3, r"unknown tree node")
    reject("unknown row", good.replace("S 1", "Z 1"), 4, 2, 3, r"unknown row type")
    reject("long row keyword", good.replace("S 1", "SS 1"), 4, 2, 3, r"unknown row type")
    reject("C with argument", hand(4, 2, 3, "C 1"), 4, 2, 3, r"wrong number of tokens")
    reject("F without count", hand(4, 2, 3, "F"), 4, 2, 3, r"wrong number of tokens")
    reject("S with set", good.replace("S 1", "S 1 1 4"), 4, 2, 3, r"wrong number of tokens")
    reject("bad sign", cert_text(4, 2, 3, ("C",), [("*", (1, 4))]), 4, 2, 3, r"sign must be")
    reject("P line after BEGIN", hand(4, 2, 3, "P + 1 4", "C"), 4, 2, 3, r"unknown tree node")
    # a B chain of 200000 nodes must not crash the checker (explicit stack)
    reject("very deep tree", hand(4, 2, 3, *["B 1 2"] * 200000), 4, 2, 3, r"unknown tree node")
    reject("very long path", hand(4, 2, 3, "F 3", "S 1", "N 1 1 4", "N 1 2 3",
                                  path=["P - 1 2"] * 100000), 4, 2, 3, r"completeness")

    section("malformed sets in every position")
    bad_sets = [("4 1", r"not strictly increasing"), ("1 1", r"not strictly increasing"),
                ("0 4", r"not an integer in 1\.\.n"), ("1 5", r"not an integer in 1\.\.n"),
                ("1 65", r"not an integer in 1\.\.n"), ("1 18446744073709551617", r"not an integer"),
                ("1 04", r"not an integer"), ("1 +4", r"not an integer"), ("-1 4", r"not an integer"),
                ("1 x", r"not an integer"), ("1", r"wrong number of tokens"),
                ("1 2 4", r"wrong number of tokens")]
    for s, why in bad_sets:
        reject(f"N row set '{s}'", good.replace("N 1 1 4", f"N 1 {s}"), 4, 2, 3, why)
        reject(f"B set '{s}'", hand(4, 2, 3, f"B {s}", "C", "C"), 4, 2, 3, why)
        reject(f"P row set '{s}' direct",
               hand(4, 2, 3, "F 2", f"P 1 {s}", "N 1 1 4", path=["P + 1 4"]), 4, 2, 3, why)
        reject(f"path set '{s}'", hand(4, 2, 3, "C", path=[f"P + {s}"]), 4, 2, 3, why)

    section("headers")
    for label, head, why in [
            ("version 2", "MMSCERT 2 4 2 3", r"unsupported certificate version"),
            ("version 01", "MMSCERT 01 4 2 3", r"unsupported certificate version"),
            ("magic", "MMSCERt 1 4 2 3", r"bad magic"),
            ("extra token", "MMSCERT 1 4 2 3 0", r"wrong number of tokens"),
            ("missing token", "MMSCERT 1 4 2", r"wrong number of tokens"),
            ("n", "MMSCERT 1 5 2 3", r"header mismatch: n"),
            ("k", "MMSCERT 1 4 3 3", r"header mismatch: k"),
            ("t low", "MMSCERT 1 4 2 2", r"header mismatch: t"),
            ("t high", "MMSCERT 1 4 2 4", r"header mismatch: t"),
            ("t = 2^64+3", f"MMSCERT 1 4 2 {2 ** 64 + 3}", r"not a valid integer"),
            ("n = 2^64+4", f"MMSCERT 1 {2 ** 64 + 4} 2 3", r"not a valid integer"),
            ("t = 03", "MMSCERT 1 4 2 03", r"not a valid integer")]:
        reject(f"header {label}", good.replace("MMSCERT 1 4 2 3", head), 4, 2, 3, why)
    reject("cli n differs", good, 5, 2, 3, r"header mismatch: n")
    reject("cli k differs", good, 4, 3, 3, r"header mismatch: k")
    reject("cli t smaller (sound, but must match)", good, 4, 2, 2, r"header mismatch: t")


# n=4, k=2, t=3: this leaf is valid under ANY literals (both N rows are forced
# alone), so sets built from it differ only in how the files hang together.
UNIVERSAL = ("F", [("S", 1), ("N", 1, (1, 4)), ("N", 1, (2, 3))])
D = ("D",)


def Bn(E, minus, plus):
    return ("B", E, minus, plus)


def fileset(pieces, n=4, k=2, t=3):
    """pieces = [(path, tree)]; file names f000, f001, ... in that order."""
    return {f"f{i:03d}.cert": cert_text(n, k, t, tree, tuple(path)) for i, (path, tree) in enumerate(pieces)}


def walk_terminates(files):
    """Independent soundness oracle for an accepted set over the sets in
    UNIVERSAL-leaf trees: for every truth assignment to the split sets, the
    proof walk from the root must reach an F leaf without revisiting a file."""
    parsed = {}
    for text in files.values():
        lines = [l.split(" ") for l in text.split("\n")[:-1]]
        b = lines.index(["BEGIN"])
        path = tuple((l[1], tuple(map(int, l[2:]))) for l in lines[1:b])
        parsed[path] = lines[b + 1:-1]
    sets = sorted({tuple(map(int, l[1:])) for body in parsed.values() for l in body if l[0] == "B"} |
                  {E for p in parsed for _, E in p})
    for assignment in itertools.product("-+", repeat=len(sets)):
        truth = dict(zip(sets, assignment))
        here, visited = (), set()
        while True:
            if here in visited or here not in parsed:
                return False
            visited.add(here)
            body = parsed[here]

            def skip(i):  # index just after the subtree starting at line i
                if body[i][0] == "B":
                    return skip(skip(i + 1))
                return i + 1 + (int(body[i][1]) if body[i][0] == "F" else 0)
            i, trail = 0, list(here)
            while body[i][0] == "B":
                E = tuple(map(int, body[i][1:]))
                sign = truth[E]
                trail.append((sign, E))
                i = i + 1 if sign == "-" else skip(i + 1)
            if body[i][0] != "D":
                if any(truth[E] != s for s, E in trail):
                    return False
                break
            here = tuple(trail)
    return True


def test_completeness():
    A, C, E = (1, 2), (1, 3), (2, 3)
    WHOLE = r"whole tree of this file is D"
    MISSING = r"completeness: no file has the path of this D leaf"
    SAME = r"completeness: two files have the same path"
    NOROOT = r"completeness: there is no root file"
    ORPHAN = r"completeness: this file is not the target of any D leaf"
    SHARED = r"completeness: a second D leaf points to"

    def bad(label, pieces, reason, t=3):
        reject(label, fileset(pieces, t=t), 4, 2, t, reason)

    def good(label, pieces):
        files = fileset(pieces)
        accept(label, files, 4, 2, 3)
        expect(ref_accepts(files, 4, 2, 3) and walk_terminates(files), f"oracles reject {label}")

    section("D leaves: self-reference")
    for n, k, t in [(4, 2, 3), (4, 2, 7), (4, 2, 10 ** 12), (1, 1, 2), (39, 8, 61523749)]:
        reject(f"one file 'D' would prove t={t}", hand(n, k, t, "D"), n, k, t, WHOLE)
    bad("orphan file proved by itself", [([], UNIVERSAL), ([("+", A)], D)], WHOLE)
    bad("both children proved by themselves",
        [([], Bn(A, D, D)), ([("-", A)], D), ([("+", A)], D)], WHOLE)
    bad("no root, one self-delegating file", [([("+", A)], D)], WHOLE)
    bad("self-delegating file listed before its parent",
        [([("-", A)], D), ([], Bn(A, D, UNIVERSAL))], WHOLE)

    section("D leaves: cycles that matching paths as SETS would allow")
    # Every leaf below is locally valid even for the FALSE claim t = 7 > C(4,2):
    # on the contradictory branches  P A + N A  is a perfect certificate.
    contra = ("F", [("P", 1, A), ("N", 1, A)])
    pieces = [([], Bn(A, D, D)), ([("-", A)], Bn(A, D, contra)), ([("+", A)], Bn(A, contra, D))]
    bad("repeated split pointing back at itself", pieces, MISSING, t=7)
    for depth in (2, 5, 40):  # no finite chain of files closes the proof
        chain = [([], Bn(A, D, D))]
        for d in range(1, depth + 1):
            chain.append(([("-", A)] * d, Bn(A, D, contra)))
            chain.append(([("+", A)] * d, Bn(A, contra, D)))
        bad(f"unrolled {depth} times", chain, MISSING, t=7)

    section("D leaves: valid shapes")
    good("two children", [([], Bn(A, D, D)), ([("-", A)], UNIVERSAL), ([("+", A)], UNIVERSAL)])
    good("one child", [([], Bn(A, UNIVERSAL, D)), ([("+", A)], UNIVERSAL)])
    good("chain of delegations",
         [([("-", A), ("+", C), ("-", E)], UNIVERSAL), ([("-", A), ("+", C)], Bn(E, D, UNIVERSAL)),
          ([("-", A)], Bn(C, UNIVERSAL, D)), ([], Bn(A, D, UNIVERSAL))])
    good("D below several B edges of one file",
         [([], Bn(A, Bn(C, UNIVERSAL, Bn(E, D, D)), D)), ([("-", A), ("+", C), ("-", E)], UNIVERSAL),
          ([("-", A), ("+", C), ("+", E)], UNIVERSAL), ([("+", A)], UNIVERSAL)])
    good("two paths that differ only in order",
         [([], Bn(A, Bn(A, UNIVERSAL, D), Bn(A, D, UNIVERSAL))),
          ([("-", A), ("+", A)], UNIVERSAL), ([("+", A), ("-", A)], UNIVERSAL)])

    section("D leaves: near-miss targets")
    root = Bn(A, Bn(C, D, UNIVERSAL), UNIVERSAL)  # its D leaf has path -A -C
    good("exact target", [([], root), ([("-", A), ("-", C)], UNIVERSAL)])
    for label, path in [("order swapped", [("-", C), ("-", A)]), ("last sign", [("-", A), ("+", C)]),
                        ("first sign", [("+", A), ("-", C)]), ("other set", [("-", A), ("-", E)]),
                        ("prefix", [("-", A)]), ("suffix", [("-", C)]),
                        ("extension", [("-", A), ("-", C), ("-", C)]),
                        ("repetition", [("-", A), ("-", A), ("-", C)])]:
        bad(f"target {label}", [([], root), (path, UNIVERSAL)], MISSING)
    bad("order-permuted twin does not count",
        [([], Bn(A, Bn(A, UNIVERSAL, D), Bn(A, D, UNIVERSAL))), ([("-", A), ("+", A)], UNIVERSAL)],
        MISSING)

    section("D leaves: the other rules")
    two = [([], Bn(A, D, D)), ([("-", A)], UNIVERSAL), ([("+", A)], UNIVERSAL)]
    bad("missing child", two[:2], MISSING)
    bad("missing root", two[1:], NOROOT)
    bad("two roots", [([], UNIVERSAL), ([], UNIVERSAL)], SAME)
    bad("second root next to a delegating one", two + [([], UNIVERSAL)], SAME)
    bad("duplicate child", two + [two[1]], SAME)
    bad("single file with a path", [([("+", A)], UNIVERSAL)], NOROOT)
    bad("unreferenced extra file", two + [([("+", C)], UNIVERSAL)], ORPHAN)
    bad("unreferenced chain",
        two + [([("-", C)], Bn(E, D, UNIVERSAL)), ([("-", C), ("-", E)], UNIVERSAL)], ORPHAN)
    bad("file for a node that is not delegated",
        [([], Bn(A, UNIVERSAL, UNIVERSAL)), ([("+", A)], UNIVERSAL)], ORPHAN)
    # a file (unreachable itself) repeats a D leaf of the root
    bad("two D leaves share a target",
        [([], Bn(A, D, Bn(C, D, D))), ([("-", A)], UNIVERSAL), ([("+", A), ("-", C)], UNIVERSAL),
         ([("+", A), ("+", C)], UNIVERSAL), ([("+", A)], Bn(C, D, UNIVERSAL))], SHARED)
    reject("D with an argument", hand(4, 2, 3, "B 1 2", "D 1", "C"), 4, 2, 3, r"wrong number of tokens")
    for token in ["d", "DD", "D1"]:
        reject(f"node {token}", hand(4, 2, 3, "B 1 2", token, "C"), 4, 2, 3, r"unknown tree node")
    reject("D as a row", hand(4, 2, 3, "F 1", "D"), 4, 2, 3, r"unknown row type")
    reject("invalid leaf behind a D", {**fileset([([], Bn(A, UNIVERSAL, D))]),
                                      "g.cert": cert_text(4, 2, 3, ("C",), [("+", A)])},
           4, 2, 3, r"g\.cert:\d+: invalid C leaf")
    pair = fileset(two)
    for field, header in [("t", "MMSCERT 1 4 2 2"), ("n", "MMSCERT 1 5 2 3"), ("k", "MMSCERT 1 4 3 3")]:
        reject(f"one file of the set has another {field}",
               {**pair, "f002.cert": pair["f002.cert"].replace("MMSCERT 1 4 2 3", header)},
               4, 2, 3, rf"f002\.cert:1: header mismatch: {field} = ")

    section("D leaves: delete / duplicate files of generated certificates")
    rng = random.Random(99)
    missing = dup = 0
    for (n, k), (t, tree, _) in CERTS.items():
        for decide in (lambda d: d < 2, lambda d: True, lambda d: rng.random() < 0.6):
            files = files_of(n, k, t, split_tree(tree, decide))
            if len(files) < 2:
                continue
            for name in list(files)[:10] + [list(files)[-1]]:
                rest = {a: b for a, b in files.items() if a != name}
                reject(f"missing {name} n={n} k={k}", rest, n, k, t, MISSING + "|" + NOROOT)
                missing += 1
            some = rng.choice(list(files))
            reject("duplicate file", {**files, "zz.cert": files[some]}, n, k, t, SAME)
            reject("uncut root next to the pieces", {**files, "zz.cert": cert_text(n, k, t, tree)},
                   n, k, t, SAME)
            dup += 2
    print(f"  {missing} missing-file and {dup} duplicate cases rejected")

    section("D leaves: exhaustive, every set of <= 3 files over one split set")
    shapes = [UNIVERSAL, D, Bn(A, UNIVERSAL, UNIVERSAL), Bn(A, D, UNIVERSAL), Bn(A, UNIVERSAL, D),
              Bn(A, D, D)]
    paths = [()] + [tuple((s, A) for s in signs) for d in (1, 2) for signs in itertools.product("-+", repeat=d)]
    options = [(p, sh) for p in paths for sh in shapes]
    combos = [c for size in (1, 2, 3) for c in itertools.combinations_with_replacement(options, size)]
    # By hand: the valid sets are 2 single files, 2*2 pairs, and among triples
    # 2*2 (two children) + 2*2*2 (a chain of two delegations) = 18.
    compare_sets([fileset(list(c)) for c in combos], exactly=18)

    section("D leaves: random delegation structures, mutated")
    pool = [A, C, E]

    def grow(depth):
        if depth >= 4 or rng.random() < 0.3:
            return UNIVERSAL
        return Bn(rng.choice(pool), grow(depth + 1), grow(depth + 1))
    sets = []
    for _ in range(6000):
        pieces = [[list(p), t_] for p, t_ in split_tree(grow(0), lambda d: rng.random() < 0.55)]
        for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):
            op = rng.randrange(8)
            i = rng.randrange(len(pieces))
            path = pieces[i][0]
            if op == 0 and len(pieces) > 1:
                pieces.pop(i)
            elif op == 1:
                pieces.append([list(path), pieces[i][1]])
            elif op == 2 and path:
                j = rng.randrange(len(path))
                path[j] = (rng.choice("-+"), rng.choice(pool))
            elif op == 3 and path:
                path.pop(rng.randrange(len(path)))
            elif op == 4:
                path.insert(rng.randint(0, len(path)), (rng.choice("-+"), rng.choice(pool)))
            elif op == 5 and len(path) > 1:
                rng.shuffle(path)
            elif op == 6:
                other = rng.randrange(len(pieces))
                pieces[i][1], pieces[other][1] = pieces[other][1], pieces[i][1]
            else:  # turn a random node into D, or a D into a leaf
                def poke(node):
                    if node[0] == "B" and rng.random() < 0.7:
                        if rng.random() < 0.5:
                            return Bn(node[1], poke(node[2]), node[3])
                        return Bn(node[1], node[2], poke(node[3]))
                    return UNIVERSAL if node == D else D
                pieces[i][1] = poke(pieces[i][1])
        rng.shuffle(pieces)
        sets.append(fileset([(p, t_) for p, t_ in pieces]))
    compare_sets(sets)


def compare_sets(sets, exactly=None):
    """Checker verdict == reference verdict, and every accepted set passes the
    independent walk-termination oracle."""
    want = [ref_accepts(f, 4, 2, 3) for f in sets]
    with ThreadPoolExecutor(max_workers=8) as pool:
        runs = list(pool.map(lambda f: run_set(f, 4, 2, 3), sets))
    yes = 0
    for files, w, r in zip(sets, want, runs):
        got = verified(r, 4, 2, 3)
        expect(got == w and r.returncode in (0, 1), f"verdict differs (ref={w}): {files} {r.stderr}")
        if got:
            yes += 1
            expect(walk_terminates(files), f"accepted set whose proof walk fails: {files}")
    if exactly is None:
        expect(yes > 100 and len(sets) - yes > 100, "differential test is one-sided")
    else:
        expect(yes == exactly, f"expected exactly {exactly} valid sets, got {yes}")
    print(f"  {len(sets)} sets: {yes} accepted (all walks terminate), {len(sets) - yes} rejected; "
          "all equal to the reference")


def test_directory_and_cli():
    section("directory contents")
    good = hand(4, 2, 3, "F 3", "S 1", "N 1 1 4", "N 1 2 3")
    d = tempfile.mkdtemp(dir=TMP)
    r = run_dir(d, 4, 2, 3)
    expect(r.returncode == 1 and "no certificate files" in r.stderr and not r.stdout,
           f"empty directory: {r}")
    with open(os.path.join(d, "a.cert"), "w") as fh:
        fh.write(good)
    expect(verified(run_dir(d, 4, 2, 3), 4, 2, 3), "control")
    sub = os.path.join(d, "sub")
    os.mkdir(sub)
    r = run_dir(d, 4, 2, 3)
    expect(r.returncode == 1 and "not a regular file" in r.stderr, "subdirectory accepted")
    os.rmdir(sub)
    link = os.path.join(d, "z.cert")
    os.symlink(os.path.join(d, "a.cert"), link)
    r = run_dir(d, 4, 2, 3)
    expect(r.returncode == 1 and "not a regular file" in r.stderr, "symlink accepted")
    os.remove(link)
    os.mkfifo(link)
    r = run_dir(d, 4, 2, 3)  # must not block
    expect(r.returncode == 1 and "not a regular file" in r.stderr, "fifo accepted")
    os.remove(link)
    with open(os.path.join(d, ".DS_Store"), "wb") as fh:
        fh.write(b"\0\0\0\1Bud1")
    r = run_dir(d, 4, 2, 3)
    expect(r.returncode == 1 and ".DS_Store" in r.stderr, "hidden junk file accepted")
    os.remove(os.path.join(d, ".DS_Store"))
    path = os.path.join(d, "a.cert")
    os.chmod(path, 0)
    if os.geteuid() != 0:
        r = run_dir(d, 4, 2, 3)
        expect(r.returncode == 1 and "cannot open" in r.stderr, "unreadable file accepted")
    os.chmod(path, 0o600)
    for target in (os.path.join(d, "does-not-exist"), path):
        r = run_dir(target, 4, 2, 3)
        expect(r.returncode == 2 and "VERIFIED" not in r.stdout, f"bad directory {target}")
    shutil.rmtree(d)
    # a hostile file name cannot forge a success line
    r = run_set({"x\nVERIFIED n=4 k=2 t=3": "junk\n"}, 4, 2, 3)
    expect(r.returncode == 1 and r.stdout == "" and "\nVERIFIED" not in r.stderr,
           "file name injection")

    section("command line")
    d = write_dir({"a.cert": good})
    for args in [[], [d], [d, "4", "2"], [d, "4", "2", "3", "x"], [d, "4", "2", "0"],
                 [d, "4", "0", "3"], [d, "4", "5", "3"], [d, "65", "2", "3"], [d, "0", "0", "3"],
                 [d, "4x", "2", "3"], [d, "4", "2", "3x"], [d, "4", "2", "+3"],
                 [d, "4", "2", " 3"], [d, "4", "2", "-3"], [d, "4", "2", str(2 ** 64 + 3)],
                 ["-j", "0", d, "4", "2", "3"], ["-j", "x", d, "4", "2", "3"],
                 [d, "4", "2", "3", "-j"], ["-j", "1025", d, "4", "2", "3"],
                 ["--count"], ["--count", "4"]]:
        r = subprocess.run([CHECK, *args], capture_output=True, text=True, timeout=60)
        expect(r.returncode == 2 and "VERIFIED" not in r.stdout, f"bad CLI {args}: {r.returncode}")
    for args in [["-j", "1", d, "4", "2", "3"], [d, "4", "2", "3", "-j", "1024"],
                 [d, "4", "-j", "3", "2", "3"]]:
        r = subprocess.run([CHECK, *args], capture_output=True, text=True, timeout=60)
        expect(verified(r, 4, 2, 3), f"good CLI {args}")
    if os.path.exists("/dev/full"):
        with open("/dev/full", "w") as full:
            r = subprocess.run([CHECK, d, "4", "2", "3"], stdout=full, stderr=subprocess.PIPE)
        expect(r.returncode != 0, "success although stdout failed")
    shutil.rmtree(d)

    section("parallel runs: deterministic first failure, one bad file among many")
    rng = random.Random(5)
    n, k = 8, 4
    t, tree, _ = CERTS[(n, k)]
    files = files_of(n, k, t, split_tree(tree, lambda d: True))
    expect(len(files) > 100, "parallel test needs many files")
    print(f"  {len(files)} files")
    names = sorted(files)
    for victim in [names[0], names[len(names) // 2], names[-1]]:
        broken = dict(files)
        broken[victim] = broken[victim][:-4]
        for j in (1, 2, 12):
            reject(f"one bad file {victim} -j {j}", broken, n, k, t,
                   re.escape(victim) + r":\d+:", extra=("-j", str(j)))
    broken = dict(files)
    chosen = sorted(rng.sample(names, min(6, len(names))))
    for c in chosen:
        broken[c] = broken[c].replace("END\n", "END\njunk\n")
    d = write_dir(broken)
    seen = {run_dir(d, n, k, t, extra=("-j", str(j))).stderr for j in [1, 2, 5, 12] * 15}
    shutil.rmtree(d)
    expect(len(seen) == 1 and chosen[0] in next(iter(seen)), f"nondeterministic: {seen}")
    accept("many files -j 12", files, n, k, t, extra=("-j", "12"))


# --------------------------------------------------------------------------
# Fuzzing
# --------------------------------------------------------------------------
def mutate(rng, files, n, k):
    files = dict(files)
    for _ in range(rng.choice([1, 1, 1, 2, 3])):
        name = rng.choice(sorted(files))
        lines = files[name].split("\n")[:-1]
        if not lines:
            continue
        i = rng.randrange(len(lines))
        toks = lines[i].split(" ")
        op = rng.randrange(18)
        random_E = fmt_set(random_set(rng, n, k))
        if op == 0:
            lines.pop(i)
        elif op == 1:
            lines.insert(i, lines[i])
        elif op == 2:
            j = rng.randrange(len(lines))
            lines[i], lines[j] = lines[j], lines[i]
        elif op == 3 and toks[0] in ("B", "P", "N"):  # replace the set
            lines[i] = " ".join(toks[:len(toks) - k]) + " " + random_E
        elif op == 4:  # replace the set by one used elsewhere
            others = [l.split(" ")[-k:] for l in lines if l[:2] in ("B ", "P ", "N ")]
            if others and toks[0] in ("B", "P", "N"):
                lines[i] = " ".join(toks[:len(toks) - k] + rng.choice(others))
        elif op == 5 and toks[0] in ("P", "N"):
            toks[0] = {"P": "N", "N": "P"}[toks[0]]
            if toks[1] in "+-":
                toks = ["P", {"+": "-", "-": "+"}[toks[1]]] + toks[2:]
            lines[i] = " ".join(toks)
        elif op == 6:
            j = rng.randrange(len(toks))
            if toks[j].isdigit():
                toks[j] = str(max(0, int(toks[j]) + rng.choice([-2, -1, 1, 2])))
                lines[i] = " ".join(toks)
        elif op == 7:
            lines[i] = "C"
        elif op == 8:  # append a cancelling pair to an F leaf
            if toks[0] == "F" and len(toks) == 2:
                E = random_E
                lits = [" ".join(l.split(" ")[-k:]) for l in lines if l[:2] in ("B ", "P ")]
                if lits and rng.random() < 0.7:
                    E = rng.choice(lits)
                lines[i] = f"F {int(toks[1]) + 2}"
                lines[i + 1:i + 1] = [f"P 1 {E}", f"N 1 {E}"]
        elif op == 9:  # replace an F leaf by C or by a trivial F leaf
            if toks[0] == "F" and len(toks) == 2 and toks[1].isdigit():
                lits = [" ".join(l.split(" ")[-k:]) for l in lines if l[:2] in ("B ", "P ")]
                new = ["C"]
                if lits and rng.random() < 0.7:
                    E = rng.choice(lits)
                    new = ["F 2", f"P 1 {E}", f"N 1 {E}"]
                    if rng.random() < 0.5:
                        new = [new[0], new[2], new[1]] if len(new) == 3 else new
                lines[i:i + 1 + int(toks[1])] = new
        elif op == 10:
            c = rng.randrange(len(lines[i]) + 1)
            lines[i] = lines[i][:c] + rng.choice(" 0123456789+-CBFMSPN\t") + lines[i][c:]
        elif op == 11 and len(files) > 1:
            del files[name]
            continue
        elif op == 12:
            files[name + "_copy"] = files[name]
            continue
        elif op == 13:  # scale every multiplier of one F leaf (stays valid)
            if toks[0] == "F" and len(toks) == 2 and toks[1].isdigit():
                f = rng.choice([2, 3, 2 ** 70, 2 ** 99, 2 ** 100])
                for r in range(i + 1, min(len(lines), i + 1 + int(toks[1]))):
                    rt = lines[r].split(" ")
                    if len(rt) > 1 and rt[1].isdigit():
                        rt[1] = str(int(rt[1]) * f)
                        lines[r] = " ".join(rt)
        elif op == 14:  # leaf <-> D
            if lines[i] in ("C", "D"):
                lines[i] = "D" if lines[i] == "C" else "C"
            elif toks[0] == "F" and len(toks) == 2 and toks[1].isdigit():
                lines[i:i + 1 + int(toks[1])] = ["D"]
        elif op in (15, 16) and "BEGIN" in lines:  # change a file's path
            b = lines.index("BEGIN")
            if op == 15:
                lits = [l[2:] for l in lines if l.startswith("B ")] or [random_E]
                lines.insert(rng.randint(min(1, b), b), f"P {rng.choice('+-')} {rng.choice(lits)}")
            elif b > 1:
                lines.pop(rng.randint(1, b - 1))
        elif op == 17 and len(files) > 1:  # two files exchange their trees
            other = rng.choice([x for x in sorted(files) if x != name])
            mine, theirs = lines, files[other].split("\n")[:-1]
            if "BEGIN" in mine and "BEGIN" in theirs:
                a, b = mine.index("BEGIN"), theirs.index("BEGIN")
                lines = mine[:a] + theirs[b:]
                files[other] = "".join(l + "\n" for l in theirs[:b] + mine[a:])
        files[name] = "".join(l + "\n" for l in lines)
    return files


def test_fuzz():
    bases = []
    rng = random.Random(1234)
    for key in [(4, 2), (6, 2), (7, 2), (9, 2), (6, 3), (7, 3), (8, 3), (9, 3), (8, 4), (9, 4)]:
        bases.append(key)

    section("differential fuzz against the naive reference checker (TRUE claims)")
    jobs = []
    for _ in range(6000):
        n, k = rng.choice(bases)
        t, tree, _ = CERTS[(n, k)]
        if rng.random() < 0.3:
            t = max(1, t - rng.randint(1, 3))
        files = files_of(n, k, t, split_tree(tree, lambda d: rng.random() < 0.25))
        jobs.append((mutate(rng, files, n, k), n, k, t))
    want = [ref_accepts(f, n, k, t) for f, n, k, t in jobs]
    with ThreadPoolExecutor(max_workers=8) as pool:
        runs = list(pool.map(lambda j: run_set(j[0], *j[1:]), jobs))
    for (f, n, k, t), w, r in zip(jobs, want, runs):
        expect(r.returncode in (0, 1), f"crash rc={r.returncode} {f}")
        expect(verified(r, n, k, t) == w, f"differs from reference (ref={w}): {f} {r.stderr}")
    print(f"  {len(jobs)} mutants: {sum(want)} accepted by both, {len(want) - sum(want)} rejected by both")

    section("soundness fuzz: FALSE claims; nothing may ever be accepted")
    pool_trees = {}
    for n, k in bases:
        tmin, tree, _ = CERTS[(n, k)]
        t = tmin + 1
        trees = [tree]
        for mode in [(1, 0), (0, 1), (1, 1)]:
            try:
                trees.append(build_tree(n, k, t, c_slack=mode[0], f_slack=mode[1]))
            except (Counterexample, NoCertificate):
                pass
        pool_trees[(n, k)] = (t, trees)
    jobs = []
    for _ in range(6000):
        n, k = rng.choice(bases)
        t, trees = pool_trees[(n, k)]
        files = files_of(n, k, t, split_tree(rng.choice(trees), lambda d: rng.random() < 0.25))
        jobs.append((mutate(rng, files, n, k), n, k, t))
    with ThreadPoolExecutor(max_workers=8) as pool:
        runs = list(pool.map(lambda j: run_set(j[0], *j[1:]), jobs))
    for (f, n, k, t), r in zip(jobs, runs):
        expect(r.returncode == 1 and "VERIFIED" not in r.stdout,
               f"SOUNDNESS: false claim n={n} k={k} t={t} rc={r.returncode}: {f}")
    histogram = {}
    for r in runs:
        m = re.search(r":\d+: ([A-Za-z ]+)", r.stderr)
        key = m.group(1).strip()[:34] if m else "?"
        histogram[key] = histogram.get(key, 0) + 1
    print(f"  {len(jobs)} mutants of false claims, all rejected; reasons:")
    for key, v in sorted(histogram.items(), key=lambda kv: -kv[1])[:8]:
        print(f"    {v:5d}  {key}")


# --------------------------------------------------------------------------
# Benchmark of the primitive
# --------------------------------------------------------------------------
def grow_below_t(rng, m, t):
    """A family with exactly m maximal members and |U(G)| < t, grown greedily
    by 'raise one element, lower one or two others' moves; also returns the
    extra sets E not in U(G) that a forced-row check would test."""
    def move(g, up_max, down_max):
        while True:
            a = list(g)
            i, j, h = rng.sample(range(8), 3)
            a[i] += rng.randint(1, up_max)
            a[j] -= rng.randint(1, down_max)
            if rng.random() < 0.5:
                a[h] -= rng.randint(1, down_max)
            if a[0] >= 1 and a[-1] <= 39 and all(x < y for x, y in zip(a, a[1:])):
                return tuple(a)
    while True:
        start = random_set(rng, 39, 8)
        if t // 40 <= U_single(start) <= t // 8:
            break
    G = [start]
    stalls = 0
    while len(G) < m:
        candidates = []
        while len(candidates) < 40:
            c = move(rng.choice(G), 2, 2)
            if not any(below(c, g) for g in G):
                candidates.append(c)
        trial = [maximal(G + [c]) for c in candidates]
        sizes = [r[0] for r in count_many(39, 8, trial)]
        good = [(s, f) for s, f in zip(sizes, trial) if s < t and len(G) < len(f) <= m]
        if not good:
            stalls += 1
            if stalls > 20:
                return grow_below_t(rng, m, t)
            continue
        G = min(good, key=lambda p: (p[0], p[1]))[1] if rng.random() < 0.5 else rng.choice(good)[1]
    extras = []
    while len(extras) < 40:
        c = move(rng.choice(G), 3, 3)
        if not any(below(c, g) for g in G):
            extras.append(c)
    return G, extras


def timing_line(name, m, families, maxima):
    count_many(39, 8, families[:20])
    res = count_many(39, 8, families)
    us = sorted(r[1] for r in res)
    print(f"  {name:38s} |G|={m:3d} (maximal {maxima:5.1f})"
          f"  mean {statistics.mean(us):6.1f} us  median {us[len(us) // 2]:6.1f}"
          f"  p99 {us[int(0.99 * len(us))]:6.1f}  memo states {statistics.mean(r[2] for r in res):6.0f}")


def benchmark_forced_path():
    section("benchmark: forced check, slow path, n=26..33 k=8 (solver-shaped families)")
    rng = random.Random(3)
    for n in (26, 30, 33):
        t = math.comb(n - 1, 7)
        ways = [[0] * (8 * n + 1) for _ in range(9)]
        ways[0][0] = 1
        for v in range(1, n + 1):
            for c in range(8, 0, -1):
                for total in range(8 * n, v - 1, -1):
                    ways[c][total] += ways[c - 1][total - v]
        acc = level = 0
        while acc + ways[8][level] < t:
            acc += ways[8][level]
            level += 1
        level -= 1  # any family from this element-sum level has |U| < t
        pool = set()
        while len(pool) < 1500:
            g = random_set(rng, n, 8)
            if sum(g) == level:
                pool.add(g)
        pool = sorted(pool)
        for m in (5, 15, 30, 60):
            direct, meets_us = [], []
            for _ in range(10):
                G = rng.sample(pool, m)
                size_g = count_many(n, 8, [G])[0][0]
                extras = []
                while len(extras) < 40:
                    g = list(rng.choice(G))
                    for _ in range(rng.randint(1, 4)):
                        g[rng.randrange(8)] += rng.randint(1, 4)
                    g = tuple(g)
                    if g[-1] <= n and all(a < b for a, b in zip(g, g[1:])) and not any(below(g, h) for h in G):
                        extras.append(g)
                meets = [maximal([tuple(map(min, X, g)) for g in G]) for X in extras]
                a = count_many(n, 8, [G + [X] for X in extras])
                b = count_many(n, 8, meets)
                c = count_many(n, 8, [[X] for X in extras])
                expect(all(x[0] == size_g + z[0] - y[0] for x, y, z in zip(a, b, c)),
                       f"inclusion-exclusion identity n={n} m={m}")
                direct += [x[1] for x in a]
                meets_us += [y[1] + z[1] for y, z in zip(b, c)]
            print(f"  n={n} |G|={m:2d}: |U(E)| + |U(meets)| {statistics.mean(meets_us):6.1f} us"
                  f"   (counting U(G+E) directly: {statistics.mean(direct):6.1f} us)")


def benchmark():
    section("benchmark: |U(G)|, n=39, k=8 (time of one count() call, inside the checker)")
    rng = random.Random(1)
    t = math.comb(38, 7)
    uniform = lambda: random_set(rng, 39, 8)
    dists = [
        ("uniform random 8-subsets", uniform),
        ("|U({g})| in [t/4, t)", lambda: _rejection(rng, uniform,
                                                     lambda g: t // 4 <= U_single(g) < t)),
        ("one rank level, sum=160 (antichain)",
         lambda: _rejection(rng, uniform, lambda g: sum(g) == 160))]
    for m in (20, 40, 80, 100):
        families, maxima, sizes = [], [], []
        for _ in range(8):
            G, extras = grow_below_t(rng, m, t)
            sizes.append(count_many(39, 8, [G])[0][0])
            maxima.append(len(maximal(G)))
            families += [G + [E] for E in extras]
        timing_line("F-leaf shape: |U(Pos)|<t, plus one E", m, families, statistics.mean(maxima))
        print(f"      (|U(Pos)| from {min(sizes)} to {max(sizes)}, t = {t})")
    for name, gen in dists:
        pool = [gen() for _ in range(3000)]
        for m in (20, 40, 80, 100):
            fams = [rng.sample(pool, m) for _ in range(300)]
            timing_line(name, m, fams, statistics.mean(len(maximal(f)) for f in fams))


def main():
    global TMP, CHECK
    start = time.time()
    with tempfile.TemporaryDirectory(dir=HERE, prefix="_tmp_test_") as tmp:
        TMP = tmp
        CHECK = os.path.join(tmp, "check")
        section("building check.cpp")
        subprocess.run([CXX, *CXXFLAGS, "-Wall", "-Wextra", "-o", CHECK,
                        os.path.join(HERE, "check.cpp")], check=True)
        test_primitive()
        make_certificates()
        test_valid()
        test_count_leaves()
        test_false_claims()
        test_forced_boundary()
        test_full_size()
        test_literal_scope()
        test_caches()
        test_streaming()
        test_swapped_children()
        test_multipliers()
        test_file_format()
        test_completeness()
        test_directory_and_cli()
        test_fuzz()
        if "--no-bench" not in sys.argv:
            benchmark_forced_path()
            benchmark()
    print(f"\n{N_CHECKS} checks, {len(FAILURES)} failures, {time.time() - start:.0f} s")
    if FAILURES:
        print("FAIL")
        sys.exit(1)
    print("PASS")


if __name__ == "__main__":
    main()
