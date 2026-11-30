# Certificate specification (version 1)

## What a certificate set proves
Parameters n, k, t. Claim:  every real vector x with x_1 >= x_2 >= ... >= x_n and x_1+...+x_n >= 0 has AT LEAST t
k-subsets E of {1..n} with x(E) := sum_{i in E} x_i >= 0.

A k-set is written as its elements in increasing order, 1-based: e_1 < e_2 < ... < e_k.
Shift order: for k-sets T, G write T <= G if t_j <= g_j for every j. Since x is nonincreasing, T <= G implies
x(T) >= x(G). For a family G of k-sets let U(G) = { k-sets T : T <= g for some g in G }. So if every g in G has
x(g) >= 0, then every T in U(G) has x(T) >= 0.   (U(empty) is empty.)

## Files
A certificate set is a directory of files. Each file is plain ASCII text:

    MMSCERT 1 <n> <k> <t>
    P + e1 ... ek          (zero or more "path literals", in order from the root: sign + means x(E) >= 0,
    P - e1 ... ek           sign - means x(E) < 0)
    BEGIN
    <tree>
    END

<tree> is one node in preorder:
 * `B e1 ... ek`          internal node splitting on the set E. It is followed by TWO subtrees: first the child with
                          the extra literal x(E) < 0, then the child with the extra literal x(E) >= 0.
 * `C`                    count leaf. Valid iff |U(Pos)| >= t, where Pos = the positive literals on the whole path
                          from the root (the file's P lines plus B-edges above this leaf).
 * `D`                    delegated: this node is proved by ANOTHER file of the set, namely the one whose path (its P
                          lines) equals, literal for literal and in order, the whole path from the root to this node.
 * `F m` followed by m lines, each one "row" with a positive integer multiplier:
       `M <mult> i`              row   x_i - x_{i+1} >= 0           (1 <= i < n)
       `S <mult>`                row   x_1 + ... + x_n >= 0
       `P <mult> e1 ... ek`      row   x(E) >= 0       valid only if E is a positive literal on the path
       `N <mult> e1 ... ek`      row  -x(E) >= 1       valid only if E is a negative literal on the path,
                                                       OR E is "forced": |U(Pos + {E})| >= t
   The leaf is valid iff every row is valid, every multiplier is a positive integer, the multiplier-weighted sum of
   the left-hand-side coefficient vectors is the ZERO vector in Z^n, and the weighted sum of right-hand sides is > 0
   (equivalently there is at least one N row).

Multipliers are decimal integers below 2^100. A checker must use exact arithmetic and must reject (not wrap) on
any overflow. No floating point anywhere in the checker.

## Completeness of the file set
All files in the directory must have the same n, k, t. Let the "path" of a file be its list of P literals.
Require ALL of:
 * exactly one file has the empty path (the root file);
 * no two files have the same path;
 * every `D` leaf, with full path p, has a file whose path is exactly p;
 * every file other than the root is the target of exactly one `D` leaf;
 * no file's whole tree is `D` (such a leaf points at its own file; without this condition the other four are
   UNSOUND: a lone root file `D` would "prove" anything).
With the fifth condition every `D` jump goes to a strictly longer path, so there are no cycles.
This version replaces the earlier "binary splitting of paths" condition.

## Why a valid certificate set proves the claim
Suppose x (nonincreasing, sum >= 0) had fewer than t nonnegative k-sums. Multiply x by a large positive constant so
that every negative k-sum is <= -1. By completeness, and by following at each B node the child that is true for x, we
reach one leaf whose whole path is true for x. (A D leaf continues in the file with the same path; each such jump
goes strictly deeper, so the walk ends at a C or F leaf.) All of U(Pos) is nonnegative, so |U(Pos)| < t: not a C leaf.
At an F leaf: M, S and P rows hold. For an N row with a negative path literal, x(E) < 0 so -x(E) >= 1. For a forced
N row, if x(E) >= 0 then all of U(Pos + {E}) would be nonnegative, at least t sets, impossible; so x(E) <= -1.
So x satisfies all rows; the weighted sum gives 0 >= (positive number). Contradiction.

## Checker requirements
 * Command:  check <directory> <n> <k> <t>.  The expected n, k, t are given on the command line and every file must
   match them. Exit status 0 and a final line `VERIFIED n=.. k=.. t=..` only if everything is valid; otherwise a
   nonzero exit status and the first failing file, line and reason. Truncated files, trailing garbage, unsorted or
   out-of-range sets, wrong element counts, unknown tokens: all must be rejected.
 * Performance matters: expect up to about 10^6 F leaves with up to ~40 rows, n <= 39, k = 8, so counting |U(G)|
   (|G| up to about 100) must take microseconds on average. C(38,7) = 12620256 is the largest t.
 * Files can be checked in parallel (e.g. one process or thread per file), but the completeness check is global.
