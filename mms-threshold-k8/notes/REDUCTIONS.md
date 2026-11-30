# Reductions for f(8) = 26

MMS(n,k): for all reals x_1..x_n with sum >= 0, at least C(n-1,k-1) k-subsets have nonnegative sum.
f(8) = 26 means: MMS(n,8) holds for every n >= 26, and fails for n = 25.

## Failure at n = 25
x = (3 repeated 22 times, -22 repeated 3 times) has sum 0. Only the 8-sets avoiding the three negative entries are
nonnegative: C(22,8) = 319770 < C(24,7) = 346104. (This half was already known.)

## R1. k | n  (Bier-Manickam, via Baranyai)
The k-subsets of [n] split into C(n-1,k-1) perfect matchings. In each matching the n/k set-sums add up to
sum x >= 0, so each matching contains a nonnegative k-set.

## R2. MMS(n,k)  =>  MMS(n+k,k)
(Hartke-Stolee state this as Lemma 3, crediting Chowdhury. Proof given here so nothing rests on the citation.)
Let x have n+k entries with sum >= 0; N+ / N- = number of k-sets with sum >= 0 / < 0.
Count disjoint pairs (B,P), B negative, P nonnegative.
 * For negative B the other n entries have sum > 0, so by MMS(n,k) they contain >= C(n-1,k-1) nonnegative k-sets.
   Hence pairs >= N- * C(n-1,k-1).
 * Each P is disjoint from exactly C(n,k) k-sets, so pairs <= N+ * C(n,k).
So N+ C(n,k) >= (C(n+k,k) - N+) C(n-1,k-1).  Since C(n,k) = (n/k) C(n-1,k-1), this gives
N+ (n/k + 1) >= C(n+k,k), i.e. N+ >= C(n+k,k) k/(n+k) = C(n+k-1,k-1).  QED

## R3. Block averaging: d | gcd(n,k) and MMS(n/d,k/d)  =>  MMS(n,k)
Not new: Dzavoronok, arXiv:2605.22708, Lemma 4.3 / Proposition 4.4.
Split [n] into n/d blocks of size d and let y_j be the block sums; sum y = sum x >= 0. By MMS(n/d,k/d), at least a
fraction (k/d)/(n/d) = k/n of the unions of k/d blocks have nonnegative sum. Average over all splittings: by symmetry
every k-set occurs as such a union equally often, so at least a fraction k/n of all k-sets is nonnegative, and
(k/n) C(n,k) = C(n-1,k-1).  QED

## What has to be computed
| n | how |
|---|---|
| 26, 27, 29, 31, 33 | computer proof (certificates) |
| 28 | R3 with d = 2 from MMS(14,4) (certificate) |
| 30 | R3 with d = 2 from MMS(15,4) (certificate) |
| 32 | R1 |
| >= 34 | R2, induction from n - 8 |

(n, k) = (26, 8) cannot be reduced by R3: it would need MMS(13,4), which is false.

## Not used
 * Hartke-Stolee Lemma 6 needs g(n-8,8) for n-8 = 18..25; these values are not proven here.
 * "Removal bound" (if x_v <= 0 then the other n-1 entries have nonnegative sum, so MMS(n-1,k) gives nonnegative
   k-sets avoiding v). Valid where MMS(n-1,k) is known, but on test cases it did not shrink the search. Dropped.
