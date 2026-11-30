# A 3-automatic sequence whose number wall is not automatic

**Scope and attribution (read first).**
- The continued fraction used here (Sections 2-3) is KNOWN: it is the expansion of the Mills-Robbins quartic over F_3,
  conjectured by W. Mills and D. Robbins (J. Number Theory 23, 1986) and proved by M. Buck and D. Robbins
  (J. Number Theory 50, 1995, 335-344); see also A. Lasjaunias (J. Number Theory 65, 1997). We include a short
  self-contained proof (via a one-step polynomial recursion) so that nothing depends on checking those references.
  We do not claim that proof is new.
- What is claimed as the point of this note is the consequence for automaticity (Theorem, Corollaries A, B).
- PRIOR WORK THAT MUST BE CITED (found by a novelty search). Lemma 7 is the classical gap property of automatic
  sets (S. Eilenberg, "Automata, Languages, and Machines" A, 1974; also J.-C. Schlage-Puchta, J. Integer Seq. 6 (2003)
  03.3.8, Theorem 3). A. Lasjaunias, notes arXiv:1711.11276, already state for this quartic that the partial quotient
  degrees are unbounded while limsup deg a_{n+1} / (sum_{i<=n} deg a_i) = 0. That fact + the Hankel/convergent
  dictionary + the gap property already give the Theorem (the square-root bound used here is a convenience, not a
  necessity). A. Lasjaunias and J.-Y. Yao, arXiv:1509.09075, Theorem 4, prove a non-automaticity result for the SAME
  quartic, for a different sequence (leading coefficients indexed by partial-quotient number). The dictionary of
  Lemma 6 appears in the number-wall literature as eq. (14) of arXiv:2503.18749.
- So the result is a SHORT COROLLARY of known ingredients. No prior statement of it was found (searched 2026-11-30);
  Conjecture 5.1 was still listed as open in arXiv:2510.19449 (Conj. 1.7), arXiv:2509.12826 (Conj. 1.2) and in a
  February 2026 seminar slide by S. Robertson. Not checked: the published Math. Comp. text of Garrett-Robertson,
  MathSciNet/zbMATH, unpublished folklore.
- The counterexample has number-wall windows of UNBOUNDED size. It says nothing about the conjecture restricted to
  walls with bounded windows, which is the situation of Garrett-Robertson's theorems on the t-adic Littlewood
  conjecture. That restricted version is untouched here.

## 0. Statements

All matrices and polynomials are over F_3 unless said otherwise. Define a sequence (a_n), n >= 0, with values in F_3 by

    a_{2m}   = (-1)^m * C(4m+1, m)   (mod 3),
    a_{2m+1} = 0.

Let H_N = det( a_{i+j} )_{0 <= i,j < N} (with H_0 = 1), and let h_N = 1 if H_N != 0 in F_3, h_N = 0 otherwise.

**Theorem.** (a_n) is 3-automatic, but (h_N) is not b-automatic for any integer b >= 2.

**Corollary A** (disproves Conjecture 5.1 of S. Garrett and S. Robertson, "Counterexamples to the p(t)-adic Littlewood
Conjecture over small finite fields", arXiv:2405.14454v2: "The number wall of a k-automatic sequence over F_q is itself a
two dimensional k-automatic sequence"). The conjecture is false for k = q = 3.

**Corollary B** (concerns a question of J.-P. Allouche, G.-N. Han and H. Niederreiter, "Perfect linear complexity profile
and Apwenian sequences", arXiv:2008.12160, Section 6: "Is the sequence of Hankel determinants of a d-automatic sequence a
d-regular sequence or, once reduced modulo some k, a d-automatic sequence?"). View a_n as an integer in {0,1,2} and let
Delta_N be the integer Hankel determinant. Then (Delta_N) is not 3-regular, and (Delta_N mod k) is not 3-automatic for
any k divisible by 3. (Nothing is claimed here about moduli k not divisible by 3.)

## 1. The series

Let f(x) = sum_{n>=0} a_n x^{n+1} = x + x^3 + ... in x F_3[[x]].

**Lemma 0.** f = x (1 - f^2)^2 = x (1 + f^2 + f^4).

*Proof.* Over Z, the equation F = x (1-F^2)^2 has a unique solution F in x Z[[x]]. By Lagrange inversion,
[x^n] F = (1/n) [w^{n-1}] (1-w^2)^{2n}. This is 0 for even n, and for n = 2m+1 it equals (-1)^m C(4m+2, m)/(2m+1).
Since C(4m+2,m) = (4m+2)/(3m+2) * C(4m+1,m) and C(4m+1,m-1) = m/(3m+2) * C(4m+1,m), we get

    C(4m+2,m)/(2m+1) = 2 C(4m+1,m)/(3m+2) = C(4m+1,m) - 3 C(4m+1,m-1)

(with C(4m+1,-1) = 0). Hence F reduces mod 3 to f. Finally (1-w^2)^2 = 1 + w^2 + w^4 in F_3[w]. QED

**Lemma 0'.** (a_n) is 3-automatic.

*Proof.* By Lemma 0, f is algebraic over F_3(x), hence so is f/x = sum a_n x^n, and Christol's theorem applies.
(A direct argument for the even-indexed terms, which together with closure under interleaving with 0 gives the claim: C(4m+1,m) = C(m + (3m+1), m).
By Kummer's theorem it is nonzero mod 3 iff adding m and 3m+1 in base 3 produces no carry. If m = sum m_i 3^i and
m_{-1} := 1, the digits of 3m+1 are m_{i-1}; so by Lucas the value is prod_{i>=0} C(m_{i-1}+m_i, m_i) if all
m_{i-1}+m_i <= 2, and 0 otherwise. Also (-1)^m = (-1)^{sum m_i}. A finite automaton computes this.) QED

Put alpha = f(1/T) = sum_{i>=1} a_{i-1} T^{-i} in F_3((1/T)). Lemma 0 says T alpha = 1 + alpha^2 + alpha^4, i.e.
alpha is a root of P(X) = X^4 + X^2 - T X + 1. (This is the quartic of Mills and Robbins.) We use deg for the usual
degree on F_3((1/T)). P has at most one root of negative degree: if g, d are two such roots then
0 = P(g) - P(d) = (g - d) ( (g+d)(g^2+d^2) + (g+d) - T ), and the second factor has degree 1, so g = d.

## 2. An explicit recursion for the convergents

Define polynomials q_n, p_n, u_n in F_3[T] by (q_0, p_0, u_0) = (1, 0, 1), eps_n = (-1)^n, and

    p_{n+1} = q_n^3,
    q_{n+1} = T q_n^3 - p_n q_n^2 - p_n^3 + eps_n p_n,
    u_{n+1} = p_n (q_n^2 - eps_n).

Put N_n = [[q_n, p_n], [p_n, u_n]] and w_n = q_n^2 - p_n^2 - eps_n.

**Lemma 1.** For all n >= 0:  (i) w_n^2 = T p_n q_n^3.   (ii) det N_n = eps_n.

*Proof of (i)*, by induction. n = 0: w_0 = 0 and p_0 = 0. Step: write q, p, w, eps for level n, and Q = q_{n+1},
P = p_{n+1} = q^3. Since q^2 + p^2 - eps = w + 2p^2 = w - p^2,

    Q = T q^3 - p (q^2 + p^2 - eps) = T q^3 - p w + p^3.

Expanding and using T p q^3 = w^2 (and 2 = -1, 3 = 0):

    Q^2 = T^2 q^6 + p^6 + w^3 + p^4 w.

(Indeed the square is T^2q^6 + p^2w^2 + p^6 - 2Tpq^3 w + 2Tp^3q^3 - 2p^4 w
 = T^2q^6 + p^6 + p^2w^2 - 2w^3 + 2p^2w^2 - 2p^4w = T^2q^6 + p^6 + w^3 + p^4w.)
By Frobenius, w^3 = q^6 - p^6 - eps (note eps^3 = eps). Hence

    w_{n+1} = Q^2 - P^2 + eps = T^2 q^6 + p^4 w + (w^3 + p^6 - q^6 + eps) = T^2 q^6 + p^4 w.

Therefore, using T^2 p^2 q^6 = w^4,

    w_{n+1}^2 = T^4 q^12 + 2 T^2 q^6 p^4 w + p^8 w^2 = T^4 q^12 - p^2 w^5 + p^8 w^2.

On the other hand Q^3 = T^3 q^9 - p^3 w^3 + p^9, so

    T P Q^3 = T^4 q^12 - (T p q^3) p^2 w^3 + (T p q^3) p^8 = T^4 q^12 - p^2 w^5 + p^8 w^2.   QED(i)

*Proof of (ii).* n = 0 is clear. With level-n notation, det N_{n+1} = q_{n+1} p (q^2 - eps) - q^6. By (i),
q_{n+1} p = T p q^3 - p^2 (q^2 + p^2 - eps) = w^2 - p^2 (w - p^2) = w^2 - w p^2 + p^4, and q^2 - eps = w + p^2.
Their product is w^3 + (p^2)^3 = q^6 - eps. Hence det N_{n+1} = -eps = eps_{n+1}.   QED

**Lemma 2 (degrees).** deg q_n = t_n := (3^n - 1)/2, and deg p_n < deg q_n (deg 0 = -infinity).

*Proof.* Induction: in the formula for q_{n+1}, the term T q_n^3 has degree 3 t_n + 1 and every other term has degree
at most 3 t_n - 1 or at most t_n - 1. So deg q_{n+1} = 3 t_n + 1 = t_{n+1}, and deg p_{n+1} = 3 t_n. QED

**Lemma 3 (matrix recursion).** Let G = [[-T, 1], [1, 0]], and let X^(3) denote the matrix obtained by cubing every
entry of X. For all n >= 1:  N_{n+1} = N_n G N_{n-1}^(3) G N_n.

*Proof.* Let (q,p,u,eps) be the data of level n-1, and Q, U, P, E the data of level n: N_n = [[Q,P],[P,U]], P = q^3,
E = eps_n = -eps. Let H = G N_{n-1}^(3) G. Since N_{n-1}^(3) = [[P, p^3],[p^3, u^3]], direct multiplication gives

    H = [[ h11, p^3 - T P ], [ p^3 - T P, P ]]        (h11 some polynomial).

From the definitions, Q + U = T q^3 - p^3 = T P - p^3. So H_12 = -(Q+U).
Also det H = (det G)^2 (det N_{n-1})^3 = eps^3 = eps = eps_{n+1}.

Let X = N_n H N_n and Y = N_{n+1} = [[Q', P'],[P', U']], where P' = Q^3 and U' = P (Q^2 - E). Both are symmetric, and
det X = E^2 det H = eps_{n+1} = det Y by Lemma 1(ii).

Key relation: det Y = -E means Q' P (Q^2 - E) - Q^6 = -E, i.e. Q' P (Q^2 - E) = Q^6 - E = (Q^2 - E)(Q^4 + E Q^2 + 1).
For n >= 1, deg Q >= 1 so Q^2 != E, hence

    (*)   P Q' = Q^4 + E Q^2 + 1.

Let v = (-P, Q)^T. Then N_n v = (-QP + PQ, -P^2 + UQ)^T = (0, E)^T. Hence X v = N_n H (0,E)^T = E N_n (H_12, H_22)^T
= E N_n (-(Q+U), P)^T. Its first entry is E(-Q^2 - QU + P^2) = E(-Q^2 - E) and its second is
E(-PQ - PU + UP) = -E P Q.
Next, Y v = ( -P Q' + Q P', -P P' + Q U' )^T = ( Q^4 - P Q', -P Q^3 + Q P (Q^2 - E) )^T = ( -E Q^2 - 1, -E P Q )^T
by (*). Since E^2 = 1, E(-Q^2 - E) = -E Q^2 - 1. So X v = Y v.

Thus D = X - Y is symmetric with D v = 0. As P != 0 and Q != 0, this forces D = t z z^T with z = (Q, P)^T for some t
in F_3(T). Then det X = det(Y + t z z^T) = det Y + t z^T adj(Y) z, and

    z^T adj(Y) z = Q^2 U' - 2 P Q P' + P^2 Q' = P Q^2 (Q^2 - E) - 2 P Q^4 + P^2 Q' = P (P Q' - Q^4 - E Q^2) = P != 0

by (*). Since det X = det Y, t = 0.   QED

## 3. The continued fraction

Define words of polynomials: Omega_0 = empty, Omega_1 = (T), and for n >= 2

    Omega_n = Omega_{n-1}, -T, Omega_{n-2}^[3], -T, Omega_{n-1},

where ^[3] means: cube every letter. For a word w = (c_1,...,c_k) let M(w) = prod_{i=1}^k [[c_i,1],[1,0]].

**Lemma 4.** M(Omega_n) = N_n for all n. Consequently alpha = [0; c_1, c_2, c_3, ...], where (c_1, c_2, ...) is the
limit word Omega_infinity (each Omega_n is a prefix of Omega_{n+1} for n >= 1).

*Proof.* M(Omega_0) = I = N_0 and M(Omega_1) = [[T,1],[1,0]] = N_1. For n >= 2,
M(Omega_n) = M(Omega_{n-1}) G M(Omega_{n-2}^[3]) G M(Omega_{n-1}), and M(w^[3]) = M(w)^(3) because cubing is a ring
endomorphism of F_3[T]. Induction using Lemma 3 gives M(Omega_n) = N_n.
For the continued fraction [0; c_1, ..., c_k] = P_k/Q_k one has M(c_1..c_k) = [[Q_k, Q_{k-1}],[P_k, P_{k-1}]].
Hence p_n/q_n is the convergent of beta := [0; c_1, c_2, ...] of index |Omega_n|, so p_n/q_n -> beta, and deg beta < 0.
By Lemma 1(i), expanding w_n^2 in characteristic 3,

    p^4 + p^2 q^2 - T p q^3 + q^4 = -1 - eps (q^2 - p^2)      (level n).

Dividing by q_n^4 gives deg P(p_n/q_n) <= -2 t_n -> -infinity. So P(beta) = 0, and beta = alpha by the uniqueness
statement in Section 1.   QED

Let d_k = deg Q_k = deg c_1 + ... + deg c_k (d_0 = 0). Note d_{|Omega_n|} = t_n.

**Lemma 5.** Every letter of Omega_infinity has degree a power of 3. For n >= 1 the largest degree in Omega_n is
3^{floor((n-1)/2)}. Consequently (a) the degrees of the partial quotients c_k are unbounded, and (b) whenever d_k >= 1,

    (deg c_{k+1})^2 <= 2 d_k - 1.

*Proof.* The first two claims follow by induction on n from the definition (the largest degree in Omega_n, n >= 2, is the
maximum of that of Omega_{n-1}, 1, and 3 times that of Omega_{n-2}; the last term is omitted when n = 2 because Omega_0
is empty). Part (a) is immediate. For (b): if deg c_{k+1} = 1
this is clear. If deg c_{k+1} = 3^j with j >= 1, then position k+1 is not inside the prefix Omega_{2j}, whose largest
degree is 3^{j-1}. Moreover the first letter after the prefix Omega_{2j} (inside Omega_{2j+1}) is -T. So
k >= |Omega_{2j}| + 1, hence d_k >= t_{2j} + 1 = (9^j + 1)/2, i.e. 9^j <= 2 d_k - 1.   QED

## 4. Hankel determinants and continued fractions

(alpha is irrational because its continued fraction is infinite, by Lemma 4.)

**Lemma 6** (classical). Let alpha = sum_{i>=1} s_i T^{-i} be irrational, with continued fraction [0; c_1, c_2, ...] and
d_k as above, and let H_N = det(s_{i+j+1})_{0<=i,j<N}. Then H_N != 0 if and only if N is one of the d_k.

*Proof.* N = 0 is clear; let N >= 1. For Q = sum_{j<N} x_j T^j, the coefficient of T^{-(i+1)} in Q alpha is
sum_j s_{i+j+1} x_j. Hence H_N = 0 iff there is Q != 0 with deg Q < N and deg ||Q alpha|| <= -N-1, where ||.|| is the
part with negative powers of T. We use two standard facts: deg ||Q_k alpha|| = -d_{k+1}; and if Q != 0 has
deg Q < d_{k+1} then deg ||Q alpha|| >= -d_{k+1}.
If N = d_k (k >= 1), then every Q != 0 with deg Q < d_k has deg ||Q alpha|| >= -d_k > -N-1, so H_N != 0.
If d_k < N < d_{k+1}, take Q = Q_k: deg Q_k = d_k < N and deg ||Q_k alpha|| = -d_{k+1} <= -N-1, so H_N = 0.   QED

## 5. Proof of the Theorem

Here s_i = a_{i-1}, so the H_N of Lemma 6 is exactly det(a_{i+j})_{0<=i,j<N}. By Lemma 4 and Lemma 6,
h_N = 1 iff N lies in D = {d_0, d_1, d_2, ...}; here d_0 = 0 and d_1 = 1.

**Lemma 7.** Let h : N -> {0,1} be b-automatic, with infinitely many 1's and with arbitrarily long runs of 0's. Then
there is an integer a >= 1 such that h vanishes on the whole block [a b^m, (a+1) b^m) for infinitely many m.

*Proof.* Take a finite automaton with output computing h(n) from the base-b digits of n, most significant digit first,
and insensitive to leading zeros. Since h has infinitely many 1's, runs of 0's starting below any fixed bound have
bounded length; so there are arbitrarily long runs of 0's starting beyond any bound. Hence for every m some run of 0's
contains a block [a_m b^m, (a_m+1) b^m) with a_m >= 1. The integers in this block are those with digit strings
rep(a_m) v, |v| = m. Let z_m be the state reached on rep(a_m). Some state z equals z_m for infinitely many m; fix one
such a = a_{m_0}. For each of those m, reading rep(a) v (|v| = m) ends in the same state as reading rep(a_m) v, which
has output 0. QED

**Proof of the Theorem.** (a_n) is 3-automatic by Lemma 0'. Suppose (h_N) is b-automatic. D is infinite, and by
Lemma 5(a) the gaps d_{k+1} - d_k = deg c_{k+1} are unbounded, so (h_N) has arbitrarily long runs of 0's. By Lemma 7
there is a >= 1 such that for infinitely many m no element of D lies in [a b^m, (a+1) b^m). Take m large among these,
and let d_k be the largest element of D below a b^m. Then d_k >= 1 and d_{k+1} >= (a+1) b^m, so the gap
g = d_{k+1} - d_k exceeds b^m. By Lemma 5(b), g^2 <= 2 d_k - 1 < 2 a b^m. Hence b^{2m} < 2 a b^m, i.e. b^m < 2a,
impossible for large m.   QED

## 6. The corollaries

**Corollary A.** In Garrett-Robertson, the number wall of S = (s_n) has entries W_{m,n} = det(s_{n+i-j})_{0<=i,j<=m}
(Definition 2.2; the transpose has the same determinant). For the one-sided sequence a, take n = m: the matrix
(a_{m+i-j}) uses only a_0..a_{2m}, and reversing the order of its columns gives (a_{i+j})_{0<=i,j<=m}. Hence
W_{m,m} = +-H_{m+1}. (This does not depend on how a is extended to negative indices.) If one instead indexes the
sequence from 1, as in their Laurent series (s_i = a_{i-1} for i >= 1, with any value s_0), the same determinant is
W_{m,m+1}(s), on the diagonal n = m+1; and Pmap(x)_{m,m+1} = x_{2m+1,0} again lies in the first column, so the argument
below is unchanged.

We must show that if the wall is a two-dimensional automatic sequence then the edge sequence m -> W_{m,m} is
automatic in some base; then so is m -> h_{m+1}, hence (h_N), contradicting the Theorem (which excludes EVERY base).
Facts used (Allouche-Shallit, "The ring of k-regular sequences", 1992, Theorems 2.3, 2.6, 2.7; also in their book
"Automatic Sequences"): for k >= 2, k-automatic sequences are closed under shifts, under u -> (u_{an+b}),
under interleaving, hence under u -> (u_{floor((an+b)/c)}) (a >= 1, b >= 0, c >= 1) and under pairing with periodic
sequences.

(i) *The format of their Section 3.2.* There a number wall is automatic when W = Pmap(tau(Tau)), where Tau is a fixed
point of a uniform two-dimensional [k,l]-morphism (here k, l >= 2, as is needed for the fixed point to fill N^2), tau is
a [k',l']-coding, and Pmap(x)_{m,n} = x_{m+n, floor((n-m)/2)} for n >= |m| (Definition 3.9). On the edge n = m this reads
W_{m,m} = tau(Tau)_{2m,0}. If phi is the [k,l]-morphism then Tau_{ki+r,0} = phi(Tau_{i,0})_{r,0} (0 <= r < k), so the
column i -> Tau_{i,0} is k-automatic. tau(Tau)_{2m,0} depends only on Tau_{floor(2m/k'),0} and on 2m mod k'. Hence
m -> W_{m,m} is k-automatic.

(ii) *Their tile description (Figure 5).* The wall is cut into tiles of a fixed shape forming a two-dimensional array
(T_{i,j}), and the conjecture asserts that this array is k-automatic (Section 4: "for any k-automatic sequence S', it is
expected that W_p(S') is a two-dimensional k-automatic sequence in the sense of Figure 5"). In Figure 5 the tiles of the
first column T_{i,1} run along the edge n = m of the cone. Since every tile has the same size and the tiles are placed
periodically, W_{m,m} is obtained from T_{floor((am+b)/c),1} by a rule depending also on m modulo a fixed period.
So again m -> W_{m,m} is k-automatic. (The paper draws a different but still periodic tile placement when k is odd and
the coded words have odd length, as can happen for k = 3; the paper does not give formulas for that case, and the
argument only uses that the edge is read periodically from the first column.)

(iii) *Plain two-dimensional k-automatic arrays* indexed directly by (m,n) with equal bases (on the region
0 <= m <= n, padded arbitrarily elsewhere): the restriction to the line n = m is k-automatic.

Answer to the "odd base" objection (our k is 3, and for odd k the original paper only draws its tile layout):
the 2025 restatement arXiv:2510.19449, co-authored by S. Robertson, indexes the wall directly by (m,n), and its
Theorem 5.2 offers, as evidence for the conjecture, a [p,p]-substitution in exactly this format for odd primes p
(including 3). That format is reading (iii), which is machine-checked.

In all three readings the number wall over F_3 of the 3-automatic sequence (a_n) is not automatic.   QED

## 6A. Strong form of Corollary A: no pair of bases works, even for the zero pattern

Later restatements of the conjecture do not fix the bases (e.g. arXiv:2510.19449, Conjecture 1.7, whose notion of a
2D automatic array allows a substitution by d x k rectangles, d,k >= 2, followed by a coding; its Theorem 5.2 treats
the wall of the zero-extended one-sided sequence on the quadrant m,n >= 0). The cone 0 <= m <= n lies in that quadrant
and its entries do not depend on how the sequence is extended.

**Theorem A+.** For all integers k, l >= 2, there is no [k,l]-automatic array Z' on N^2 which agrees on the cone
0 <= m <= n with the zero pattern Z(m,n) = [W_{m,n} != 0].
(Z' is arbitrary outside the cone. We do NOT ask the automaton to recognise the cone itself.)

[k,l]-automatic: a finite automaton reads the base-k digits of m and the base-l digits of n in parallel, most
significant first, the shorter string padded with leading zeros, and outputs Z'(m,n). We may assume that extra leading
(0,0) letters do not change the state.

**Lemma 8a** (codings). If T is a fixed point of a uniform [k,l]-substitution phi (k,l >= 2, T_{0,0} = s0) and
U_{k'i+r, l'j+t} = tau(T_{i,j})_{r,t} for a [k',l']-coding tau (any k',l' >= 1), then U is [k,l]-automatic.
*Proof.* Use states (sigma, r, t), starting at (s0,0,0). On input (x,y) write r k + x = k' x' + r_new and
t l + y = l' y' + t_new. Since r <= k'-1 we have r k + x <= k k' - 1, so x' < k; similarly y' < l. Move to
(phi(sigma)_{x',y'}, r_new, t_new) and output tau(sigma)_{r,t}. The digit streams x', y' spell floor(m/k') and
floor(n/l') with the same length as the input, and at the end r = m mod k', t = n mod l'.   QED

Standard closure facts (valid also when k != l): arrays/sets recognised in this way are closed under Boolean
operations; under adding the condition "n in X" for an l-recognisable set X; under bounded quantification "for all
m' < m" with n fixed (m' and m are both read in base k, and m' has no more digits than m); and the projection of a
recognised set of pairs to either coordinate is recognisable in the corresponding base (after a left quotient by 0*).

**Lemma 8** (top row). Let M >= 2 be even, s = (3^M+1)/2 and n_M = 2*3^M - 1. Then a_j = 0 for
n_M - s + 1 <= j <= n_M, while a_{n_M - s} != 0 and a_{n_M + 1} != 0. Consequently W_{m,n_M} = 0 for 0 <= m < s and
W_{s,n_M} != 0 (and s <= n_M, so all these entries lie in the cone).

*Proof.* a_{2mu} != 0 iff the base-3 digits of mu, with mu_{-1} := 1, satisfy mu_{i-1} + mu_i <= 2 for all i
(Lemma 0'); odd-indexed terms vanish. The largest such mu below 3^M has digits 2 in positions M-1, M-3, ..., 1 and 0
elsewhere (greedy from the top; M even), i.e. mu* = 3(3^M - 1)/4; the next one is 3^M. So a_{2mu*} != 0,
a_{2*3^M} != 0 and a_j = 0 strictly between: a run of length 2*3^M - 2mu* - 1 = s ending at n_M.
Now W_{m,n} = det(a_{n+i-j})_{0<=i,j<=m}; put n = n_M. For m < s the first row (a_n, a_{n-1}, ..., a_{n-m}) is zero.
For m = s, every entry on or above the diagonal is a_{n-(j-i)} with 0 <= j-i <= s, hence zero except the corner
(i,j) = (0,s), which is a_{n-s} != 0; and every subdiagonal entry is a_{n+1}. Expanding along row 0, the remaining
minor is lower triangular with diagonal a_{n+1}. So W_{s,n} = (-1)^s a_{n-s} a_{n+1}^s != 0.   QED

*Proof of Theorem A+.* Suppose such Z' exists.
(1) l is a power of 3. Row 0 of Z' is the indicator of {n : a_n != 0} (row 0 lies in the cone). It is
l-automatic, and 3-automatic. It is not ultimately periodic (infinitely many 1's and, by Lemma 8, arbitrarily long
runs of 0's). By Cobham's theorem l and 3 are multiplicatively dependent, so l is a power of 3.
(2) Let X = {n_M : M even >= 2}. It is 3-recognisable, hence l-recognisable by (1). Let
G = {(m,n) : n in X, Z'(m,n) = 1, and Z'(m',n) = 0 for all m' < m}.
By the closure facts G is recognised, and by Lemma 8, G = {((3^M+1)/2, 2*3^M - 1) : M even >= 2}.
(3) k is a power of 3. The projection of G to m is {(3^M+1)/2 : M even >= 2}. It is k-recognisable and 3-recognisable
and not ultimately periodic, so by Cobham's theorem k is a power of 3.
(4) k = l. Write k = 3^i, l = 3^j. G is the graph of a bijection between two infinite sets, with n = 4m - 3.
Suppose i < j. For (m,n) in G, the base-k string of m has about M/i digits and the base-l string of n about M/j, so for
large M the word for (m,n) begins with more than P+1 letters of the form (digit of m, 0), where P is the number of
states of an automaton for G, and the first letter has a nonzero digit of m. By the pumping lemma applied to letters
2..P+1 there is a nonempty factor in this block that can be repeated. The new word encodes (m', n) with the SAME n
(only leading zeros were added to its track) and a longer, hence larger, m'. So (m,n), (m',n) are in G with m != m',
contradiction. The case i > j is symmetric (pump the leading digits of n). So k = l.
(5) k = l = 3^i. The restriction of a [k,k]-automatic array to the diagonal is k-automatic, and the diagonal lies in
the cone. So N -> [H_N != 0] (= Z'(N-1,N-1) for N >= 1) is k-automatic, contradicting the Theorem.   QED

(Cobham's theorem is the only outside input beyond the Theorem and the standard closure facts. Review of 6A: an AI
reviewer found one step of an earlier version invalid; the text above includes its fixes and was not re-reviewed by it.)

**Corollary B.** Delta_N = H_N (mod 3). If an integer sequence is k-regular then its reduction modulo any M >= 2 is
k-automatic (Allouche-Shallit 1992, Corollary 2.4). The same argument works for every base b >= 2: (Delta_N) is not
b-regular for any b, and (Delta_N mod M) is not b-automatic when 3 | M. In particular, if (Delta_N) were 3-regular, (Delta_N mod 3)
would be 3-automatic, and so would (h_N). If (Delta_N mod k) were 3-automatic with 3 | k, reducing mod 3 gives the same
conclusion. Both contradict the Theorem.   QED

*What Corollary B does not do.* The question asks "d-regular or, once reduced modulo some k, d-automatic". For this
example we answer the regularity part negatively, and the modular part only for 3 | k. Nothing is shown for k prime to
3. (Such a statement cannot hold for every integer lift of (a_n): replacing the values 1 by 4 gives a 3-automatic
sequence congruent to (a_n) mod 3 whose determinants Delta_N, N >= 1, are all even.)

## Appendix. An explicit 3-automaton for (a_n)  (not needed for the proof)

Read the base-3 digits of n LEAST significant first, starting in state q0; a_n is the output of the final state.
Extra leading zeros do not change the output.

    state  output   digit 0  digit 1  digit 2
    q0     1        q1       q2       q0
    q1     1        q1       q3       q4
    q2     0        q2       q2       q2
    q3     0        q2       q1       q2
    q4     2        q5       q2       q4
    q5     2        q5       q6       q0
    q6     0        q2       q5       q2

Checked against the definition for all n < 3^18 by the independent verifier (and reported there as proved for all n by
a product construction with an automaton read off the digit formula), and rechecked for all n < 3^13 by checks/main/check_dfa.py.
Note for experiments: with b = 3, the number of distinct 3-kernel windows of (h_N) grows very slowly, because telling
kernel elements apart needs prefixes of length of order 3^e at depth e. Finite data alone can make (h_N) LOOK
3-automatic; the proof above shows it is not.

## Machine verification (Lean 4, Mathlib v4.36.0)

Sources: lean/Proofs/NumberWall/*.lean (build: `cd lean && lake build`).  Independent restatements written
from scratch, using only Mathlib notions plus the definitions transcribed from the paper:
`lean/MyStatement.lean` (the Theorem) and `lean/MyStatementWall.lean` (Corollary A).
All depend only on the axioms propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`, no added axioms.

Covered by Lean: the Theorem (3-automatic AND zero pattern not b-automatic for every b >= 2); W_{m,m} = +-H_{m+1};
Corollary A in the form of Definitions 3.8+3.9 of arXiv:2405.14454v2 (all k,l >= 2, all codings), also with the series
indexed from 1; Corollary A for standard 2D k-automatic arrays (equal bases); the modulus part of Corollary B (3 | M).
NOT covered by Lean: Theorem A+ (Section 6A; it additionally uses Cobham's theorem);
reading (ii) of Corollary A (the Figure 5 tile picture, for which the paper gives no formulas in the
odd case); the "not 3-regular" part of Corollary B (needs the Allouche-Shallit reduction theorem); matching the paper's
prose to these formal definitions cannot be checked by Lean and rests on judgement.
