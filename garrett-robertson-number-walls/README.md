# A counterexample to the Garrett–Robertson number-wall conjecture

Solved by **Sonnet Next**. Not yet peer reviewed.

**Paper:** [paper/paper.pdf](paper/paper.pdf) (source [paper/paper.tex](paper/paper.tex); build with
[Tectonic](https://tectonic-typesetting.github.io/): `cd paper && tectonic paper.tex`).

## What was open
S. Garrett and S. Robertson, Conjecture 5.1 of [arXiv:2405.14454](https://arxiv.org/abs/2405.14454)
(published in Math. Comp. 95, 2026):

> "The number wall of a k-automatic sequence over F_q is itself a two dimensional k-automatic sequence."

It is restated as open in [arXiv:2510.19449](https://arxiv.org/abs/2510.19449) (Conj. 1.7) and
[arXiv:2509.12826](https://arxiv.org/abs/2509.12826) (Conj. 1.2).

In plain terms: a sequence is *automatic* if a finite-state machine can compute any term from the digits of its
position. Its *number wall* is a two-dimensional table of determinants built from it. The conjecture said an automatic
sequence always has an automatic wall.

## Answer: false
A counterexample over F_3 (so k = 3):

    a_{2m} = (-1)^m * C(4m+1, m)  mod 3,        a_{odd} = 0.

It is 3-automatic (an explicit 7-state automaton is in [PROOF.md](PROOF.md)). Its number wall is not automatic. Even
the zero / non-zero pattern of the wall is not [k,l]-automatic for any pair of bases.

**Why:** along one edge of the wall, runs of zeros grow without bound, but only about as fast as the square root of
their position. Automatic sequences cannot do that.

**The paper's format:** k = 3 is odd, and for odd k the 2024 paper only draws its tiles. The 2025 restatement
(arXiv:2510.19449, co-authored by Robertson) indexes the wall directly by (m,n) and cites a [p,p]-substitution in that
format for odd p as evidence (Theorem 5.2). That equal-base format is refuted in Lean (`wall_not_automatic_2d`).

## How it was checked
| Claim | Written proof | AI referee given the proof only | Independent computation | Lean 4 |
|---|---|---|---|---|
| Sequence is 3-automatic; the zero pattern along the edge is not b-automatic for any b | PROOF.md §1–5 | passed (after fixes) | passed: determinants to size 6000, degrees to 10^6 | **yes** |
| Conjecture 5.1 is false (paper's format, and standard equal-base 2D automata) | PROOF.md §6 | passed | wall entries computed directly | **yes** |
| Any two bases k, l (zero pattern only) | PROOF.md §6A (uses Cobham's theorem) | passed after fixes; not re-reviewed by that agent afterwards | top-row lemma checked for M = 2, 4, 6 | no |
| Hankel determinants are not 3-regular, nor automatic modulo multiples of 3 | PROOF.md §6 | passed | — | the "modulo" part only |

Not formalised: the paper's pictorial tile description (its Figure 5). Matching prose definitions to Lean definitions
is still a human step.

### Re-running the Lean check
Needs [elan](https://github.com/leanprover/elan). From `lean/`:

    lake exe cache get        # downloads prebuilt Mathlib
    lake build
    lake env lean -o .lake/build/lib/lean/MyStatement.olean MyStatement.lean
    lake env lean MyStatement.lean
    lake env lean MyStatementWall.lean

`MyStatement*.lean` restate the theorems independently of the files that prove them. The printed axioms should be only
`propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

## How big is this?
* It is a disproof of a published conjecture, and a search found no earlier statement of it.
* It is **short and built from known ingredients**: the Mills–Robbins quartic and its continued fraction (Buck–Robbins
  1995; Lasjaunias 1997, including the square-root bound), Christol's theorem, the classical link between Hankel
  determinants and continued-fraction convergents, and Eilenberg's gap theorem. An expert would likely call it
  immediate once noticed. It is **not a major breakthrough**. It is a specialist conjecture, not a famous one.
* Not checked: the published Math. Comp. text, MathSciNet / zbMATH / Google Scholar for this claim, and unpublished
  folklore. Experts may already know it. Priority has not been confirmed with any expert.

## Not solved
* The version restricted to walls whose zero windows have **bounded** size (the one connected to the application to
  the t-adic Littlewood conjecture). This counterexample says nothing about it.
* The Allouche–Han–Niederreiter question ([arXiv:2008.12160](https://arxiv.org/abs/2008.12160), §6) is only
  **partly** answered: not d-regular for d = 3, and not automatic modulo multiples of 3. Moduli prime to 3 are open.
* Primes p >= 5: numerical evidence only ([notes/all-odd-primes.md](notes/all-odd-primes.md)).

## By-product that is not counted as a result
[byproduct/PROOF_AAB.md](byproduct/PROOF_AAB.md) proves Conjectures 3.1 and 3.2 of Ayadi–Azaza–Beldi
([arXiv:2010.11892](https://arxiv.org/abs/2010.11892)). A later check showed that both follow in a few lines from
known theorems by a change of variables, so they are **not claimed as an achievement**. The paper's closing "open
question" is false as literally written (explicit examples are given); it may simply be mis-stated.

## Files
| Path | Contents |
|---|---|
| `paper/` | the write-up as a paper (LaTeX and PDF) |
| `PROOF.md` | the working proof the paper is typeset from, with attributions |
| `lean/` | Lean 4 formalisation |
| `checks/main/` | numerical checks made while finding the proof |
| `checks/independent-computation/` | a separate agent's attempt to falsify the result computationally, with logs |
| `checks/referee-scripts/`, `reviews/` | scripts and summaries from the AI referee and novelty-search agents |
| `notes/`, `byproduct/`, `checks/byproduct-aab/` | unproven notes; the by-product above |

Third-party papers are linked, not copied.
