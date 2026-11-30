# All-n check of the induction steps of Lemma 1 and Lemma 3: generic point of T*p*q^3 = w^2, u = (eps+p^2)/q, over F_3.
from sympy import symbols, together, fraction, Poly, Matrix, expand
p,q=symbols('p q')
def zero(e):
    num,den=fraction(together(e))
    assert not Poly(expand(den),p,q,modulus=3).is_zero
    return Poly(expand(num),p,q,modulus=3).is_zero
for eps in (1,-1):
    w=q**2-p**2-eps
    T=w**2/(p*q**3)
    u=(eps+p**2)/q                      # Lemma 1(ii) at level n-1
    Q=T*q**3-p*q**2-p**3+eps*p; P=q**3; U=p*(q**2-eps); E=-eps
    W=Q**2-P**2-E
    print("eps",eps,"L1(i) step",zero(W**2-T*P*Q**3),"L1(ii) step",zero(Q*U-P**2-E))
    # next level
    Q2=T*Q**3-P*Q**2-P**3+E*P; P2=Q**3; U2=P*(Q**2-E)
    G=Matrix([[-T,1],[1,0]])
    N0=Matrix([[q**3,p**3],[p**3,u**3]]); N1=Matrix([[Q,P],[P,U]]); N2=Matrix([[Q2,P2],[P2,U2]])
    D=N1*G*N0*G*N1-N2
    print("  Lemma 3 entries vanish:",[zero(D[i,j]) for i in range(2) for j in range(2)])
    print("  negative control (wrong sign of G) fails:", not zero((N1*Matrix([[T,1],[1,0]])*N0*Matrix([[T,1],[1,0]])*N1-N2)[0,0]))
