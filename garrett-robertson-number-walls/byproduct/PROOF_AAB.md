# Proof of Conjectures 3.1 and 3.2 of Ayadi-Azaza-Beldi

## READ FIRST: this is NOT a significant new result
A novelty check found no published proof of the general case, but showed that both conjectures follow in a few lines
from the known Mills-Robbins expansion (Buck-Robbins 1995, Lasjaunias 1997) by a change of variables (verified
symbolically here):
 Let y(T) = [0, c_1, c_2, ...] be the root of y^4 + y^2 - T y + 1 = 0; every c_i is +-T^(3^k).
 (E1): take L^2 = -1/C (in a finite/ramified extension) and x = L y.  Then (E1) becomes the Mills-Robbins equation at
       T = L A^2.      (E2): take L^2 = C and x = L y; (E2)/C^2 is that equation at T = A^2/L^3.
 Then x = L [0, c_1, c_2, ...] = [0, c_1/L, L c_2, c_3/L, ...], and since 3^k -+ 1 is even only even powers of L
 survive, so the quotients lie in F_3[T] when C | A. (The convergent identities are polynomial identities, so they
 specialise.)  This bypasses the paper's unproved step (3.17).
Also: for constant C some cases are literally in the literature (Lasjaunias 1997 prints the C = -1, A = T case, and the
observation alpha(T) = beta^2(sqrt T) with beta = 1/(T + beta^3)).
A journal version exists: Indian J. Pure Appl. Math. 53 (2022) 968-988, doi 10.1007/s13226-021-00203-8; its publisher
abstract still says "conjecturally" (body not read).
The longer self-contained proof below was refereed (valid) but should be regarded as a verification, not a discovery.

---

Source: K. Ayadi, A. Azaza, S. Beldi, "Diophantine approximation and continued fraction expansion for quartic power
series over F_3", arXiv:2010.11892v1 (22 Oct 2020). All arithmetic is over F_3, so 2 = -1.

## 0. Statements

Let A, C be nonzero polynomials in F_3[T], A not constant, C | A.

**Conjecture 3.1** (assumes deg C <= deg A, automatic here). Let alpha in F_3((1/T)) be the root of negative degree of
    (E1)  C^2 x^4 + 2C x^2 - A^2 x + 1 = 0.
Define words: Omega_0 = empty, Omega_1 = (A^2), and
    Omega_{2n+1} = Omega_{2n}, 2A^2, C^{-2} * Omega_{2n-1}^[3], 2A^2, rev(Omega_{2n}),
    Omega_{2n+2} = Omega_{2n+1}, A^2/C, (2C)^{-1} * Omega_{2n}^[3], 2A^2, (2C)^{-1} * Omega_{2n+1}.
Then alpha = [0, Omega_infinity].

**Conjecture 3.2** (deg A > deg C). Let alpha be the root of negative degree of
    (E2)  x^4 + C x^2 - A^2 x + C^2 = 0.
Define Omega_0 = empty, Omega_1 = (A^2/C^2), and
    Omega_{2n+1} = Omega_{2n}, 2A^2/C^2, C^2 * Omega_{2n-1}^[3], 2A^2/C^2, rev(Omega_{2n}),
    Omega_{2n+2} = Omega_{2n+1}, 2A^2/C, C * Omega_{2n}^[3], 2A^2/C^2, C * Omega_{2n+1}.
Then alpha = [0, Omega_infinity].

Notation (as in the paper): ^[3] cubes every letter; rev reverses; for B != 0 and a word w = (w_1, w_2, ...),
B * w = (B w_1, B^{-1} w_2, B w_3, B^{-1} w_4, ...).

Index ranges: the line for Omega_{2n+1} is used for n >= 1 and the line for Omega_{2n+2} for n >= 0.
For Conjecture 3.2 the standing hypotheses C | A, deg A > deg C and "root of negative degree" are taken from the
paper's context (equation (W2), Theorem 2.3, Remark 3.2).
Typos in arXiv v1 that do not change the conjectures: Omega_2 as listed in the proof of Theorem 3.1 (second letter
should be A^2/C); the derivation of (E1) prints -A^2 alpha^2 for -A^2 alpha; Lemma 3.5 prints 2A^2/C for odd n
where (3.34) and the conjecture have A^2/C.

The paper states that its authors observed these by computer but could not prove them (the gap is their equality (3.17)).

## 1. Matrices

For a word w = (c_1..c_k) put M(w) = A(c_1)...A(c_k), A(c) = [[c,1],[1,0]]. Then det M(w) = (-1)^k,
M(rev w) = M(w)^T, M(w^[3]) = M(w)^(3) (entrywise cube; Frobenius is a ring map), and if M(w) = [[m11,m12],[m21,m22]],

    M(B * w) = [[B m11, m12], [m21, m22 / B]]      if k is odd,                               (1.1)
    M(B * w) = [[m11, B m12], [m21 / B, m22]]      if k is even.                              (1.2)

*Proof of (1.1), (1.2)* (identities over F_3(T)). A(Bc) = diag(B,1) A(c) diag(1,1/B) and
A(c/B) = diag(1/B,1) A(c) diag(1,B). Multiplying these alternately, the diagonal factors between consecutive letters
are diag(1,1/B) diag(1/B,1) = (1/B) I and diag(1,B) diag(B,1) = B I, alternately. The k-1 scalars multiply to 1 if k
is odd and to 1/B if k is even. So M(B*w) = diag(B,1) M(w) diag(1,1/B) if k is odd, and
(1/B) diag(B,1) M(w) diag(1,B) if k is even.   QED

Also, M(c_1..c_k) = [[K(c_1..c_k), K(c_1..c_{k-1})], [K(c_2..c_k), *]] (continuants), so
[0, c_1, ..., c_k] = M_{21} / M_{11}.

## 2. Conjecture 3.1

alpha = beta^2 where beta solves C beta^4 - A beta + 1 = 0. Define P_0 = 0, Q_0 = 1 and for n >= 1, with
kappa_n = 1 (n odd), kappa_n = -1/C (n even):

    P_n = kappa_n Q_{n-1}^3,        Q_n = kappa_n (A Q_{n-1}^3 - C P_{n-1}^3).

**2.1 Polynomiality.** For n odd this is clear. For n even, Q_{n-1} = A Q_{n-2}^3 - C P_{n-2}^3 is divisible by C
(as C | A), so P_n, Q_n are polynomials.  Degrees: with a = deg A, c = deg C, induction gives deg P_n < deg Q_n,
deg Q_n = 3 deg Q_{n-1} + a (n odd), 3 deg Q_{n-1} + a - c (n even). In particular deg Q_n -> infinity.

**2.2 Invariant.** Let I_n = Q_n^4 - A P_n Q_n^3 + C P_n^4. Write a_ = Q_{n-1}, p = P_{n-1}, k = kappa_n. Then
 I_n = k^4 [ (A a_^3 - C p^3)^3 (A a_^3 - C p^3 - A a_^3) + C a_^12 ]
     = k^4 C [ a_^12 - p^3 (A^3 a_^9 - C^3 p^9) ] = k^4 C (a_^4 - A p a_^3 + C p^4)^3 = k^4 C I_{n-1}^3.
Since I_0 = 1, induction gives I_n = 1 for n even and I_n = C for n odd.

**2.3 Determinants.** With k = kappa_n: P_n Q_{n-1} - P_{n-1} Q_n = k (a_^4 - A p a_^3 + C p^4) = k I_{n-1}
= (-1)^{n-1}.

**2.4 The matrices.** Let N_0 = I (identity) and for n >= 1
    N_n = [[ Q_n^2, P_n^2 / kappa_n ], [ P_n^2, R_n ]],     R_n = P_{n-1}^2 kappa_n (Q_{n-1}^4 - I_{n-1}).
All entries are polynomials (P_n^2/kappa_n = kappa_n Q_{n-1}^6; use C | Q_{n-1} when n is even).
Claim: det N_n = (-1)^n.  With k, a_, p as above and L = I_{n-1}: Q_n p = k (A a_^3 p - C p^4) = k (a_^4 - L). Hence
    Q_n^2 R_n = k^3 (a_^4 - L)^3 = k^3 (a_^12 - L^3),   and   P_n^4 / kappa_n = k^3 a_^12.
So det N_n = -(k L)^3 = -(-1)^{3(n-1)} = (-1)^n.  (N_0 = I is of this form with det 1.)

**2.5 Recursion.** Claim: N_n = M(Omega_n) for all n >= 0.
n = 0: both are I. n = 1: Q_1 = A, P_1 = 1, R_1 = 0, so N_1 = [[A^2,1],[1,0]] = M(A^2).
Assume the claim up to level n >= 1. Note |Omega_m| = m (mod 2) because det M(Omega_m) = det N_m = (-1)^m.
The two defining formulas, for n+1, read (when n = 1 the middle block is empty, and the second formula holds for it):
  n even:  Omega_{n+1} = Omega_n, -A^2, C^{-2} * Omega_{n-1}^[3], -A^2, rev(Omega_n);
  n odd:   Omega_{n+1} = Omega_n, A^2/C, (-1/C) * Omega_{n-1}^[3], -A^2, (-1/C) * Omega_n.
(2C = -C.) Write Q = Q_n, P = P_n, S = R_n, and Q' , P', S' for level n+1.

*Case n even.* Here |Omega_{n-1}| is odd, kappa_{n-1} = 1, kappa_n = -1/C, kappa_{n+1} = 1, I_n = 1.
With a_ = Q_{n-1}, p = P_{n-1}: N_{n-1} = [[a_^2, p^2],[p^2, r]] (r = R_{n-1}), P = -a_^3/C, Q = A P + p^3.
By (1.1), K := M(C^{-2} * Omega_{n-1}^[3]) = [[C^{-2} a_^6, p^6],[p^6, C^2 r^3]], and C^{-2} a_^6 = P^2.
Let H = G K G with G = [[-A^2,1],[1,0]]. Then H is symmetric,
    H_22 = K_11 = P^2,     H_12 = -A^2 P^2 + p^6 = -A^2 P^2 + (Q - AP)^2 = Q^2 + A P Q,     det H = det K = -1.
We must show N_n H N_n^T = N_{n+1}, i.e. H = Z := N_n^{-1} N_{n+1} N_n^{-T}. As det N_n = 1,
N_n^{-1} = [[S, C P^2],[-P^2, Q^2]]. Z is symmetric and det Z = det N_{n+1} = -1.
N_{n+1} = [[Q'^2, P'^2],[P'^2, S']], P' = Q^3, S' = P^2 (Q^4 - 1), and P Q' = A P Q^3 - C P^4 = Q^4 - I_n = Q^4 - 1.
 * Z_22 = P^4 Q'^2 - 2 P^2 Q^2 P'^2 + Q^4 S' = P^2 [ (P Q')^2 - Q^8 - Q^4 ] = P^2 [ (Q^4-1)^2 - Q^8 - Q^4 ] = P^2.
 * Z_12 = (S, C P^2) N_{n+1} (-P^2, Q^2)^T = S (Q^8 - (PQ')^2) + C P^2 ( -P^2 Q^6 + P^2 Q^6 - P^2 Q^2 )
        = -S (Q^4 + 1) - C P^4 Q^2.
   det N_n = 1 reads Q^2 S + C P^4 = 1. Hence
   Q^2 Z_12 = -(1 - C P^4)(Q^4 + 1) - C P^4 Q^4 = -Q^4 - 1 + C P^4.
   And Q^2 H_12 = Q^4 + A P Q^3. The difference Q^2 H_12 - Q^2 Z_12 = 2Q^4 + A P Q^3 - C P^4 + 1 = 1 - I_n = 0.
So H and Z are symmetric, have equal (1,2) and (2,2) entries, equal determinants, and (2,2) entry P^2 != 0.
Hence their (1,1) entries agree too.

*Case n odd.* Here |Omega_{n-1}| is even, |Omega_n| odd, kappa_{n-1} = -1/C (if n >= 3), kappa_n = 1, I_n = C.
N_{n-1} = [[a_^2, -C p^2],[p^2, r]] (for n = 1: a_ = 1, p = 0, r = 1, which is N_0 = I), P = a_^3, Q = A P - C p^3.
By (1.2) with B = -1/C, K := M(B * Omega_{n-1}^[3]) = [[a_^6, B(-C^3 p^6)], [p^6/B, r^3]]
   = [[P^2, C^2 p^6], [-C p^6, r^3]].
Let H = E1 K E2, E1 = [[A^2/C,1],[1,0]], E2 = [[-A^2,1],[1,0]]. Direct multiplication, using C p^3 = AP - Q:
   H_22 = P^2,   H_21 = C^2 p^6 - A^2 P^2 = Q^2 + A P Q,   H_12 = (A^2 P^2 - C^2 p^6)/C = -H_21 / C,
   det H = det K = det N_{n-1}^3 = (-1)^{n-1} = 1.
M3 := M(B * Omega_n) = [[-Q^2/C, P^2],[P^2, -C S]] by (1.1) (N_n is symmetric since kappa_n = 1). det M3 = det N_n = -1.
We must show N_n H M3 = N_{n+1}, i.e. H = Z := N_n^{-1} N_{n+1} M3^{-1}, where
N_n^{-1} = [[-S, P^2],[P^2, -Q^2]], M3^{-1} = [[C S, P^2],[P^2, Q^2/C]], det Z = det N_{n+1} = 1 = det H.
N_{n+1} = [[Q'^2, -C P'^2],[P'^2, S']], P' = -Q^3/C, S' = P^2 (1 - Q^4/C), and
P Q' = P ( -(A/C) Q^3 + P^3 ) = (C P^4 - A P Q^3)/C = (I_n - Q^4)/C = 1 - Q^4/C,
so (P Q')^2 = 1 + Q^4/C + Q^8/C^2. Also det N_n = -1 reads Q^2 S = P^4 - 1.
Compute N_{n+1} (P^2, Q^2/C)^T = ( (PQ')^2 - Q^8/C^2 , P^2 Q^2 / C )^T = ( 1 + Q^4/C , P^2 Q^2/C )^T. Therefore
 * Z_22 = P^2 (1 + Q^4/C) - Q^2 P^2 Q^2 / C = P^2.
 * Z_12 = -S (1 + Q^4/C) + P^4 Q^2/C. Then Q^2 Z_12 = -(P^4 - 1)(1 + Q^4/C) + P^4 Q^4/C = 1 - P^4 + Q^4/C, while
   Q^2 H_12 = -(Q^4 + A P Q^3)/C. Multiplying the difference Q^2 Z_12 - Q^2 H_12 by C gives
   C - C P^4 + 2 Q^4 + A P Q^3 = C - (Q^4 - A P Q^3 + C P^4) = C - I_n = 0.
 * For Z_21 compute N_{n+1} (C S, P^2)^T = ( C Q'^2 S - C P'^2 P^2 , P'^2 C S + S' P^2 )^T
   = ( C S Q'^2 - Q^6 P^2/C , S Q^6/C + P^4 - P^4 Q^4/C )^T. Then
   Z_21 = (P^2, -Q^2) . (that) = C S (PQ')^2 - Q^6 P^4/C - S Q^8/C - Q^2 P^4 + P^4 Q^6/C
        = S ( C (PQ')^2 - Q^8/C ) - Q^2 P^4 = S (C + Q^4) - Q^2 P^4.
   So Q^2 Z_21 = (P^4 - 1)(C + Q^4) - Q^4 P^4 = C P^4 - C - Q^4, while Q^2 H_21 = Q^4 + A P Q^3.
   Their difference is C P^4 - C - 2Q^4 - A P Q^3 = I_n - C = 0.
So H and Z agree in the entries (1,2), (2,1), (2,2), have the same determinant, and H_22 = P^2 != 0; hence H = Z.
This completes the induction.   QED (2.5)

**2.6 All letters are non-constant polynomials.** (This includes the paper's unproved (3.17).)
Claim: for every m, every letter of Omega_m is a polynomial of positive degree, and every letter in an ODD position of
Omega_m is divisible by C and has degree > c.  Recall a >= 1, a >= c.
m = 1: A^2, with 2a > c. m = 2: (A^2, A^2/C, -A^2, -A^2/C); deg A^2/C = 2a - c >= a >= 1.
Induction step to n+1 (n >= 2), assuming the claim for n and n-1; let L = |Omega_n| = n (mod 2), k = |Omega_{n-1}|.
A letter -A^2 sitting in an odd position satisfies the claim (C | A^2, 2a > c).
*n even* (L even, k odd). Positions of the four appended pieces: -A^2 at L+1 (odd); the j-th middle letter at L+1+j,
so odd position iff j even; -A^2 at L+2+k (odd); the j-th letter of rev(Omega_n) at L+2+k+j, odd iff j even.
Middle letters of C^{-2} * w^[3], w = Omega_{n-1}: j odd: w_j^3/C^2, with C | w_j and deg w_j > c: polynomial of degree
3 deg w_j - 2c >= c + 3 > 0 (even position: fine). j even: C^2 w_j^3: divisible by C, degree >= 2c + 3 > c.
rev(Omega_n): its j-th letter is letter L+1-j of Omega_n, whose position is odd iff j is even (L even). Done.
*n odd* (L odd, k even). A^2/C at position L+1 (even), degree 2a - c >= 1. Middle letter j at L+1+j: odd iff j odd.
(-1/C) * w^[3]: j odd: -w_j^3/C, divisible by C (indeed by C^2), degree 3 deg w_j - c >= 2c + 3 > c. j even:
-C w_j^3, positive degree. Then -A^2 at L+2+k (odd). The j-th letter of (-1/C) * Omega_n at L+2+k+j: odd iff j even.
j even: -C w_j (w = Omega_n): divisible by C, degree c + deg w_j > c. j odd: -w_j/C with C | w_j, deg w_j > c:
polynomial of positive degree.   QED

**2.7 Conclusion.** By 2.6 each [0, Omega_m] is a finite continued fraction with partial quotients of positive degree,
and Omega_m is a prefix of Omega_{m+1} (m >= 1). So theta = [0, Omega_infinity] exists and
[0, Omega_m] -> theta. By 2.5 and Section 1, [0, Omega_m] = P_m^2 / Q_m^2. By 2.3, |P_m/Q_m - P_{m-1}/Q_{m-1}| =
1/|Q_m Q_{m-1}| -> 0, so P_m/Q_m -> some beta with |beta| < 1, and by 2.2
C x^4 - A x + 1 = I_m / Q_m^4 -> 0 at x = P_m/Q_m. Hence C beta^4 + 1 = A beta, and theta = beta^2.
Squaring: C^2 theta^4 + 2C theta^2 + 1 = A^2 theta, i.e. theta satisfies (E1), |theta| < 1.
(E1) has only one root of negative degree: if x, y are two, subtracting gives
(x - y) (A^2 - C^2 (x+y)(x^2+y^2) - 2C (x+y)) = 0, and the second factor has degree 2a because
deg(C^2 (x+y)(x^2+y^2)) <= 2c - 3 < 2a and deg(C(x+y)) <= c - 1 < 2a. So theta = alpha.   QED Conjecture 3.1.

## 3. Conjecture 3.2   (deg A = a > c = deg C)

alpha = beta^2 where -beta^4 - A beta + C = 0. P_0 = 0, Q_0 = 1, and with kappa_n = 1 (n odd), C (n even),
mu_n = kappa_n / C:
    P_n = kappa_n Q_{n-1}^3,        Q_n = mu_n (A Q_{n-1}^3 + P_{n-1}^3).
**3.1 Polynomiality.** n even: P_n = C Q_{n-1}^3 and Q_n = A Q_{n-1}^3 + P_{n-1}^3 are polynomials by induction.
n = 1: P_1 = 1, Q_1 = A/C. n odd >= 3: P_n = Q_{n-1}^3, and Q_n = (A/C) Q_{n-1}^3 + P_{n-1}^3 / C, where
P_{n-1} = C Q_{n-2}^3 because n-1 is even, so P_{n-1}^3 / C = C^2 Q_{n-2}^9.
Degrees: deg P_n < deg Q_n, deg Q_n = 3 deg Q_{n-1} + a - c (n odd), 3 deg Q_{n-1} + a (n even); so deg Q_n -> infinity.
**3.2** I_n := C Q_n^4 - A P_n Q_n^3 - P_n^4. With a_ = Q_{n-1}, p = P_{n-1}, m = mu_n:
 I_n = m^4 [ C (A a_^3 + p^3)^3 (A a_^3 + p^3 - A a_^3) - C^4 a_^12 ] = m^4 C [ p^3 (A^3 a_^9 + p^9) - C^3 a_^12 ]
     = -m^4 C (C a_^4 - A p a_^3 - p^4)^3 = -m^4 C I_{n-1}^3.
I_0 = C, so by induction I_n = C (n even), I_n = -1 (n odd).
**3.3** P_n Q_{n-1} - P_{n-1} Q_n = m (C a_^4 - A p a_^3 - p^4) = m I_{n-1} = (-1)^{n-1}.
**3.4** N_0 = I and N_n = [[Q_n^2, z_n P_n^2], [P_n^2, R_n]] with z_n = 1 (n odd), 1/C (n even), and
R_n = y_n P_{n-1}^2 (C Q_{n-1}^4 - I_{n-1}) with y_n = 1/C (n odd), 1 (n even). Here C Q_{n-1}^4 - I_{n-1} is
C (Q^4 - 1) for n odd and C Q^4 + 1 for n even, so R_n is a polynomial; z_n P_n^2 is too.
det N_n = (-1)^n: Q_n p = m (C a_^4 - I_{n-1}) =: m W. Then Q_n^2 R_n = y_n m^2 W^3 = y_n m^2 (C^3 a_^12 - I^3),
and z_n P_n^4 = z_n m^4 C^4 a_^12 (as kappa_n = m C). In both parities y_n = z_n m^2 C, so
det N_n = -y_n m^2 I^3 = -z_n m^4 C I^3 with I = I_{n-1}. n odd: m = 1/C, I = C, z = 1: det = -1.
n even: m = 1, I = -1, z = 1/C: det = +1.
**3.5 Claim N_n = M(Omega_n).** n = 0, 1: Q_1 = A/C, P_1 = 1, R_1 = 0 (as C Q_0^4 - I_0 = 0): N_1 = M(A^2/C^2).
The formulas for n+1 (for n = 1 the middle block is empty):
 n even: Omega_{n+1} = Omega_n, -A^2/C^2, C^2 * Omega_{n-1}^[3], -A^2/C^2, rev(Omega_n);
 n odd:  Omega_{n+1} = Omega_n, -A^2/C,  C * Omega_{n-1}^[3],  -A^2/C^2, C * Omega_n.
*n even* (I_n = C, kappa_n = C). N_{n-1} = [[a_^2, p^2],[p^2, r]], P = C a_^3, Q = A a_^3 + p^3 = AP/C + p^3.
K = M(C^2 * Omega_{n-1}^[3]) = [[C^2 a_^6, p^6],[p^6, r^3/C^2]] by (1.1); K_11 = P^2.
H = G K G, G = A(-A^2/C^2): symmetric, H_22 = P^2, H_12 = -(A^2/C^2) P^2 + (Q - AP/C)^2 = Q^2 + APQ/C, det H = -1.
Z = N_n^{-1} N_{n+1} N_n^{-T}, N_n^{-1} = [[S, -P^2/C],[-P^2, Q^2]] (det N_n = 1: Q^2 S - P^4/C = 1).
Level n+1: N_{n+1} = [[Q'^2, P'^2],[P'^2, S']], P' = Q^3, Q' = (A Q^3 + P^3)/C, S' = P^2 (Q^4 - 1), and
P Q' = (A P Q^3 + P^4)/C = (C Q^4 - I_n)/C = Q^4 - 1. det Z = -1.
 * Z_22 = P^2 [ (PQ')^2 - Q^8 - Q^4 ] = P^2.
 * Z_12 = S (Q^8 - (PQ')^2) - (P^2/C)(-P^2 Q^6 + Q^2 S') = -S (Q^4 + 1) + P^4 Q^2 / C.
   Q^2 Z_12 = -(1 + P^4/C)(Q^4+1) + P^4 Q^4/C = -Q^4 - 1 - P^4/C. And Q^2 H_12 = Q^4 + APQ^3/C.
   Q^2 (Z_12 - H_12) = -2Q^4 - 1 - (P^4 + A P Q^3)/C = Q^4 - 1 - (C Q^4 - I_n)/C = I_n/C - 1 = 0.
 Symmetry, determinants and Z_22 = P^2 != 0 give Z = H.
*n odd* (I_n = -1, kappa_n = 1). N_{n-1} = [[a_^2, p^2/C],[p^2, r]] (n = 1: N_0 = I: a_=1, p=0, r=1),
P = a_^3, Q = (A a_^3 + p^3)/C, so p^3 = CQ - AP. By (1.2), K = M(C * Omega_{n-1}^[3]) =
[[a_^6, C p^6/C^3],[p^6/C, r^3]] = [[P^2, p^6/C^2],[p^6/C, r^3]].
H = E1 K E2, E1 = A(-A^2/C), E2 = A(-A^2/C^2). Direct multiplication gives H_22 = P^2,
H_21 = (p^6 - A^2 P^2)/C^2 = Q^2 + APQ/C, H_12 = (p^6 - A^2 P^2)/C = C H_21, det H = det K = 1.
M3 = M(C * Omega_n) = [[C Q^2, P^2],[P^2, S/C]] (N_n symmetric, (1.1)), det -1, with det N_n = Q^2 S - P^4 = -1.
Z = N_n^{-1} N_{n+1} M3^{-1}, N_n^{-1} = [[-S, P^2],[P^2, -Q^2]], M3^{-1} = [[-S/C, P^2],[P^2, -C Q^2]], det Z = 1.
Level n+1: N_{n+1} = [[Q'^2, P'^2/C],[P'^2, S']], P' = C Q^3, Q' = A Q^3 + P^3, S' = P^2 (C Q^4 + 1), and
P Q' = A P Q^3 + P^4 = C Q^4 - I_n = C Q^4 + 1.
N_{n+1} (P^2, -C Q^2)^T = ( (PQ')^2 - C^2 Q^8 , -C Q^2 P^2 )^T = ( 1 - C Q^4 , -C Q^2 P^2 )^T.
 * Z_22 = P^2 (1 - C Q^4) - Q^2 (-C Q^2 P^2) = P^2.
 * Z_12 = -S (1 - C Q^4) - C Q^2 P^4; Q^2 Z_12 = -(P^4 - 1)(1 - C Q^4) - C Q^4 P^4 = 1 - P^4 - C Q^4.
   Q^2 H_12 = C Q^4 + A P Q^3. Difference Z - H: 1 - P^4 - 2CQ^4 - A P Q^3 = 1 + (C Q^4 - A P Q^3 - P^4) = 1 + I_n = 0.
 * N_{n+1} (-S/C, P^2)^T = ( -(S Q'^2 - C^2 Q^6 P^2)/C , -C Q^6 S + P^4 (C Q^4 + 1) )^T, so
   Z_21 = P^2 ( -S Q'^2/C + C Q^6 P^2 ) - Q^2 ( -C Q^6 S + C Q^4 P^4 + P^4 )
        = S ( C Q^8 - (PQ')^2 / C ) - Q^2 P^4 = S (-2 Q^4 - 1/C) - Q^2 P^4 = S (Q^4 - 1/C) - Q^2 P^4.
   Q^2 Z_21 = (P^4 - 1)(Q^4 - 1/C) - Q^4 P^4 = -P^4/C - Q^4 + 1/C. Q^2 H_21 = Q^4 + A P Q^3/C.
   C (Z - H) Q^2 = -P^4 - 2C Q^4 + 1 - A P Q^3 = 1 + (C Q^4 - A P Q^3 - P^4) = 1 + I_n = 0.
 Equal determinants and H_22 != 0 give Z = H.   QED (3.5)

**3.6 Letters.** Claim: every letter of Omega_m is a polynomial of positive degree, and every letter in an EVEN position
is divisible by C and has degree > c.
m = 1: A^2/C^2, degree 2(a-c) >= 2. m = 2: (A^2/C^2, -A^2/C, -A^2/C^2, C * A^2/C^2 = A^2/C):
A^2/C = C (A/C)^2 is divisible by C and has degree 2a - c > c.
Step to n+1, L = |Omega_n|, k = |Omega_{n-1}| (parities n, n-1).
*n even* (L even, k odd): -A^2/C^2 at the odd positions L+1 and L+2+k: positive degree. Middle j-th letter at L+1+j:
even iff j odd. C^2 * w^[3]: j odd: C^2 w_j^3, divisible by C, degree >= 2c+3 > c. j even: w_j^3/C^2 where C | w_j,
deg w_j > c: positive degree. rev(Omega_n): j-th letter at L+2+k+j is even iff j odd, and it is letter L+1-j of
Omega_n, in an even position iff j odd. Done.
*n odd* (L odd, k even): -A^2/C at the even position L+1: divisible by C, degree 2a - c > c. Middle j-th letter at
L+1+j: even iff j even. C * w^[3]: j even: w_j^3/C with C | w_j, deg w_j > c: divisible by C^2, degree >= 2c+3 > c.
j odd: C w_j^3: positive degree. -A^2/C^2 at the odd position L+2+k. C * Omega_n: j-th letter at L+2+k+j: even iff j
odd. j odd: C w_j: divisible by C, degree c + deg w_j > c. j even: w_j/C with C | w_j, deg w_j > c: positive degree.
QED

**3.7 Conclusion.** As in 2.7: theta = [0,Omega_infinity] = lim P_m^2/Q_m^2 = beta^2, beta = lim P_m/Q_m,
|beta| < 1, and I_m/Q_m^4 -> 0 gives C - A beta - beta^4 = 0. Then A^2 theta = (C - beta^4)^2 = C^2 - 2C theta^2 +
theta^4, i.e. theta^4 + C theta^2 - A^2 theta + C^2 = 0. Uniqueness: for two roots x, y of negative degree,
(x - y)(A^2 - (x+y)(x^2+y^2) - C (x+y)) = 0 and the second factor has degree 2a. So theta = alpha.
QED Conjecture 3.2.

## 4. Consequences: irrationality exponent 2 with unbounded partial quotients

Let (c_1, c_2, ...) = Omega_infinity (for E1, and likewise for E2) and d_k = sum_{i<=k} deg c_i.
(i) Let M_m be the largest degree of a letter in Omega_m (a = deg A, c = deg C). The recursion gives, for n >= 2,
M_{n+1} <= max( M_n + c, 3 M_{n-1} + 2c, 2a ). Hence M_m <= L 3^{m/2} for a suitable constant L (induction on the
stronger bound M_m <= L 3^{m/2} - c). A letter that first appears in Omega_{n+1} comes after the whole of Omega_n,
whose total degree is 2 deg Q_n >= kappa 3^n for a constant kappa > 0. Hence deg c_{k+1} <= L' sqrt(d_k) for all
large k. So limsup deg c_{k+1} / d_k = 0: the irrationality exponent of alpha is exactly 2.
(ii) The middle block of Omega_{n+1} consists of the letters of Omega_{n-1} cubed and multiplied by C^{+-1} or C^{+-2},
so M_{n+1} >= 3 M_{n-1} - 2c. Both M_2 and M_3 exceed c (Omega_2 contains A^2/C, of degree 2a - c > c under either set
of hypotheses, or for E1 also A^2). So for n >= 3, M_{n+1} - c >= 3 (M_{n-1} - c) > 0; starting the two parity
classes at M_2 and M_3, M_m tends to infinity. So the partial quotients are unbounded.
Consequently these alpha are not hyperquadratic (Voloch, de Mathan: a hyperquadratic element has either bounded
partial quotients or exponent > 2).
(iii) Consequence for number walls. The coefficient sequence of alpha in 1/T is 3-automatic (Christol). By Lemma 6 of
PROOF.md, H_N != 0 iff N is some d_k. These N have arbitrarily long gaps by (ii). If N -> [H_N != 0] were
b-automatic, Lemma 7 of PROOF.md would give a >= 1 and infinitely many m with no d_k in [a b^m, (a+1) b^m); then the
gap after the largest d_k < a b^m exceeds b^m, so by (i) b^m < L' sqrt(d_k) < L' sqrt(a b^m), i.e. b^m < L'^2 a,
impossible for large m. Hence every such (A,C) gives a further counterexample to Conjecture 5.1 of Garrett-Robertson
through the edge argument of Corollary A. (This does NOT give the two-different-bases form, Theorem A+, for these
other sequences: that would need an analogue of Lemma 8.)

## 5. A remark on the paper's closing "Open question"

The paper asks: if deg a_i > 0, D has positive degree, D | a_1 and [a_n, ..., a_1] = D^{-1} [a_1, ..., a_n], is it
true that n is even and a_{n-k} = a_{k+1} / D^{(-1)^k} for all k?  As literally stated, NO, and both parts fail:
 * odd n:  D = T^2, (a_1,...,a_5) = (T^3, T, T - 1, T^3 + T + 1, T);  the identity holds over Z, n = 5.
 * even n: D = T^3 - T^2 + 1, (a_1,...,a_6) = (DT, T, T^2 - T, T^2, DT + T, T);  the identity holds over Z, but
   a_5 != D a_2 (also over F_3).   (This second example was found by the referee of this note.)
So no general lemma with only these hypotheses can supply the divisibility needed in (3.17); one has to use the
special structure of the words, as in 2.6 / 3.6. We make no claim about what the authors intended to ask.
