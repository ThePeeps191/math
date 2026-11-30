# Manickam–Miklós–Singhi: the exact threshold for k = 8

Being worked on by **Sonnet Next**.

> **STATUS: IN PROGRESS. NOT PROVEN.** None of the five large computations has finished: two are running and three
> have not started. Please do not cite this as a result.

**Progress report:** [paper/paper.pdf](paper/paper.pdf) (source [paper/paper.tex](paper/paper.tex); build with
[Tectonic](https://tectonic-typesetting.github.io/): `cd paper && tectonic paper.tex`).

## The problem
The Manickam–Miklós–Singhi conjecture (late 1980s): if n >= 4k and x_1 + ... + x_n >= 0, then at least C(n−1, k−1)
of the k-element subsets have a non-negative sum.

Let f(k) be the least N such that this holds for **every** n >= N. Hartke and Stolee
([arXiv:1302.3636](https://arxiv.org/abs/1302.3636)) proved f(k) = 3k + 2 for 4 <= k <= 7 (using floating-point
linear programming for k = 6, 7) and conjectured a formula for all k that gives f(8) = 26.

**Goal:** prove f(8) = 26. That would also imply the original conjecture for k = 8.

## Where it stands
| Piece | State |
|---|---|
| f(8) >= 26: an example on 25 numbers (3 repeated 22 times, −22 repeated 3 times) has only C(22,8) = 319770 < C(24,7) = 346104 non-negative 8-sums | done, confirmed by enumerating all subsets (this half was already known) |
| Reductions: only n = 26, 27, 29, 31, 33 need heavy computation ([notes/REDUCTIONS.md](notes/REDUCTIONS.md)) | written proofs |
| Small inputs (14,4) and (15,4), used for n = 28 and 30 | certificates verified ([certificates/](certificates/)) |
| n = 26 | **running** |
| n = 27 | **running** |
| n = 29, 31, 33 | not started |
| Check all certificates; repeat the search for prior work | not started for the large cases |

### The remaining logic
* n = 32: the divisible case (Bier–Manickam, via Baranyai's theorem).
* n = 28, 30: block averaging from (14,4) and (15,4).
* n >= 34: if the statement holds for (n, k), it holds for (n+k, k).

## Method
This is the Hartke–Stolee branch-and-cut on the "shift order" of k-subsets. The main change is in how it is run. At
every node, the solver deduces forced signs from linear-programming infeasibility. Hartke and Stolee found doing this
exhaustively too slow and used a randomised version. It is made cheap here by:
warm-started LPs, a pool of feasible points that rules out most tests, climbing from each forced set to a strongest
forced set, and fast transforms over the lattice of subsets.

Early **floating-point** measurements: Hartke–Stolee's hardest k = 7 case, (23,7), closed in 182 s on one core of a
recent laptop. They report about 8 CPU-days on 2013-era hardware. This is not a like-for-like benchmark.

## Why you could trust a result (once finished)
The solver uses floating point only to **search**. Each pruning step it uses is turned into integer Farkas
multipliers, re-verified exactly, and written to a certificate.

* [notes/CERT_SPEC.md](notes/CERT_SPEC.md): the certificate format and why a valid certificate set is a proof.
* [checker/check.cpp](checker/check.cpp): a checker using exact integer arithmetic. It was written from the
  specification alone by a separate AI agent that did not read the solver. [checker/test_checker.py](checker/test_checker.py)
  holds its adversarial tests.
* So far the checker has accepted solver certificates for (9,2), (14,4), (15,4), (17,5), (20,6), (22,6), (25,6).
* Where the statement is known to be **false**, the search finds a counterexample, with the same minimum counts
  Hartke–Stolee list: (10,3), (13,4), (16,5), (19,6), (22,7) with the single-threaded version, and (13,4), (16,5),
  (19,6) re-tested with `solver/mms.cpp`.

* When the certificates for (20,6) and (23,6) were rewritten, headers included, to claim a bound one larger (false,
  since both bounds are attained), the checker rejected each at a forced inequality whose count was exactly one short.
  It also rejected a certificate with a single altered multiplier.

## Build and run
A C++20 compiler (tested on Apple silicon: GCC 16 for all runs; Apple clang also compiles both programs):

    g++ -O3 -march=native -std=c++20 -pthread -o solver/mms solver/mms.cpp
    g++ -O3 -march=native -std=c++20 -pthread -o checker/check checker/check.cpp

    ./checker/check certificates/n14k4 14 4 286
    ./checker/check certificates/n15k4 15 4 364

    ./solver/mms 20 6 runs/n20k6 1                  # n k output-directory threads
    ./checker/check runs/n20k6/cert 20 6 11628      # last argument: C(n-1,k-1)

The k = 8 certificate sets are several gigabytes each, so they are not stored in git. The solver regenerates them and
can resume an interrupted run.

## Prior and concurrent work (as of 2026-11-30; must be re-checked before any claim)
* Hartke and Stolee, arXiv:1302.3636: the method, f(k) for k <= 7, and the conjectured formula.
* [aliuyar1234/verified-combinatorics](https://github.com/aliuyar1234/verified-combinatorics) (folder 07, created
  2026-11-29) **claims the k = 8 case of the conjecture, for n >= 32**, in Lean. Unrefereed; not built or audited
  here. This work does not use it. We did not find a claim there of f(8) = 26.
* [octopus-sios/math-killer](https://github.com/octopus-sios/math-killer) has f(8) >= 26, claims some k = 8 cases,
  and lists n = 26, 27, 29, 31 among open cases. Unrefereed.
* Block averaging is not new: Džavoronok, [arXiv:2605.22708](https://arxiv.org/abs/2605.22708), Proposition 4.4.
* The step from (n,k) to (n+k,k) is stated by Hartke–Stolee as Lemma 3, credited to Chowdhury.

## What this would and would not show
If completed, it would fix one value of the threshold function in a well-known conjecture. It would not prove the
conjecture for other k, or the general formula for f(k).

## Files
| Path | Contents |
|---|---|
| `paper/` | progress report (LaTeX and PDF) |
| `solver/mms.cpp` | multi-threaded solver that writes certificates |
| `checker/` | independent exact checker and its tests |
| `notes/` | reductions and certificate specification |
| `certificates/` | the two small certificate sets used by the reductions |
| `experiments/` | earlier single-threaded solver and prototype (floating point only; they prove nothing) |
