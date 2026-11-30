# Working notes: structure for every odd prime p (h = (p+1)/2)   [main session, 2026-11-30]

PRIOR WORK (found later): for p = 3 the representation alpha = gamma^2 is already in Lasjaunias, J. Number Theory 65
(1997) and survey arXiv:1711.11276; the survey says for [T, T^r, ...]^((r+1)/2), r > 3, no continued fraction is known.
Nothing below for p >= 5 is proved.

KEY FACT. Let X with X^h = T, and gamma = [0; X, X^p, X^{p^2}, ...]  (so gamma = 1/(X + gamma^p), i.e. gamma^{p+1} + X gamma - 1 = 0).
Then alpha := gamma^h satisfies  T alpha = (1 - alpha^2)^h   (raise gamma X = 1 - gamma^{p+1} to the power h), and alpha is in F_p((1/T)).
Coefficients: alpha = sum a_n T^{-n-1}, a_{2m} = (-1)^m C((p+1)m + (p-1)/2, m) mod p, a_odd = 0.
p = 3 gives the Mills-Robbins quartic. (So Mills-Robbins quartic root = square of the Mahler-type element with T = X^2.)

CONTINUANTS. z_0=1, z_1=X, z_{n+1} = X z_n^p + z_{n-1}^{p^2}; z_n = K(X, X^p, ..., X^{p^{n-1}}), deg_X z_n = (p^n-1)/(p-1) = t_n.
Somos form: z_{n+1} z_{n-1}^p = z_n^{p+1} - (-1)^n.
All exponents of z_n are = [n odd] mod p+1, so q_n := z_n^h and p_n := z_{n-1}^{ph} lie in F_p[T], deg q_n = t_n.
p_n/q_n are convergents of alpha, each followed by a partial quotient of degree exactly 1:
 alpha - (z_{n-1}^p/z_n)^h ~ h gamma^{h-1} (gamma - z_{n-1}^p/z_n), deg_T = -(2 t_n + 1).

NUMERICS (checks/main/bm.cpp, words.py): p=5,7 partial quotient degrees are (2i+1) p^j; Omega_{n+1} = Omega_n H_n Omega_n,
H_n = Y_n Omega_{n-1}^{(p)} Y_n^R, deg Y_n = (p(p-3) t_{n-1} + p - 1)/2. Gap bound g^2 <= 2D observed (N=40000).
Middle convergent before the Frobenius block has degree (p^n+1)/2.
OPEN HERE: prove the existence of unbounded partial quotients + sublinear bound for p >= 5.
