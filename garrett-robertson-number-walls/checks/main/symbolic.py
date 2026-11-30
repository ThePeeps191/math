# Symbolic verification over GF(3) of the induction step and of the matrix identities (p,q,T indeterminates).
from sympy import symbols, Poly, GF, expand, factor_list, Matrix
T,p,q=symbols('T p q')
K=GF(3, symmetric=False)
def P3(e): return Poly(expand(e), T,p,q, domain=K)
for eps in (1,-1):
    J = lambda P,Q,E,t=T: P**4 + P**2*Q**2 - t*P*Q**3 + Q**4 + 1 + E*(Q**2 - P**2)
    P1 = q**3
    Q1 = T*q**3 - p*q**2 - p**3 + eps*p
    U1 = p*(q**2 - eps)
    J0 = P3(J(p,q,eps)); J1 = P3(J(P1,Q1,-eps))
    quo, rem = J1.div(J0) if False else (None,None)
    # J0 is linear in T: J0 = W - T*p*q^3. Substitute T = W/(p q^3) and clear denominators.
    W = p**4 + p**2*q**2 + q**4 + 1 + eps*(q**2 - p**2)
    J1_T = Poly(expand(J(P1,Q1,-eps)), T)
    d = J1_T.degree()
    num = sum(c*W**(d-i)*(p*q**3)**(d-(d-i)) for (i,),c in [((m[0]),cf) for m,cf in J1_T.terms()] for _ in [0]) if False else None
    num = 0
    for (i,), c in J1_T.terms():
        num += c * W**i * (p*q**3)**(d-i)
    print(f"eps={eps}: deg_T(J_next)={d}; J_next vanishes on J=0:", P3(num).is_zero)
    # determinant identity: det N' - (-eps) == (eps - q^2) * J_n
    u_free = symbols('u')
    lhs = P3(Q1*U1 - P1**2 + eps)
    rhs = P3((eps - q**2)*J(p,q,eps))
    print("  det identity  det(N_{n+1}) + eps == (eps - q^2)*J_n :", lhs==rhs)
    # Try to express J_next as an explicit polynomial multiple of J
    try:
        quo = J1.exquo(J0)
        fl = factor_list(quo.as_expr(), T,p,q, modulus=3)
        print("  J_next = J_n * C, with C factoring as:", fl)
    except Exception as ex:
        print("  not an exact polynomial multiple:", type(ex).__name__)
