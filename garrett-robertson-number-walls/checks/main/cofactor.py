from sympy import symbols, Poly, GF, expand
T,p,q,e=symbols('T p q e')
K=GF(3, symmetric=True)
for eps in (1,-1):
    J=lambda P,Q,E: P**4+P**2*Q**2-T*P*Q**3+Q**4+1+E*(Q**2-P**2)
    Q1=T*q**3-p*q**2-p**3+eps*p
    J1=Poly(expand(J(q**3,Q1,-eps)),T)
    W=Poly(p**4+p**2*q**2+q**4+1+eps*(q**2-p**2),p,q,domain=K)
    L=Poly(-p*q**3,p,q,domain=K)
    co={m[0]:Poly(c,p,q,domain=K) for m,c in J1.terms()}
    get=lambda i: co.get(i,Poly(0,p,q,domain=K))
    c2=get(3).exquo(L)
    c1=(get(2)-c2*W).exquo(L)
    c0=(get(1)-c1*W).exquo(L)
    assert (get(0)-c0*W).is_zero
    print("eps",eps)
    print(" C2 =",c2.as_expr()); print(" C1 =",c1.as_expr()); print(" C0 =",c0.as_expr())
    C=c2.as_expr()*T**2+c1.as_expr()*T+c0.as_expr()
    chk=Poly(expand(J(q**3,Q1,-eps)-C*J(p,q,eps)),T,p,q,domain=K)
    print(" J_next - C*J == 0 :",chk.is_zero)
