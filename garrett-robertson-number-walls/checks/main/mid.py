# denominator of the "middle" convergent of degree (p^n+1)/2, factored; compare with z_n data
import sys
from cfp import pq
from sympy import symbols, Poly, GF, factor_list
T,X=symbols('T X')
def mul(a,b,p):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%p
    return r
def add(a,b,p):
    n=max(len(a),len(b)); return [((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(n)]
for p,ns in ((5,(1,2,3)),(7,(1,2))):
    t=lambda n:(p**n-1)//(p-1)
    W=pq(p,2*t(4 if p==5 else 3)+8,10**6)
    for n in ns:
        m=(p**n+1)//2
        Qp,Q=[0],[1]; Pp,P=[1],[0]; d=0
        for a in W:
            Q,Qp=add(mul(a,Q,p),Qp,p),Q; P,Pp=add(mul(a,P,p),Pp,p),P; d+=len(a)-1
            if d>=m: break
        poly=lambda c:Poly(list(reversed(c)),T,domain=GF(p,symmetric=True))
        print(f"p={p} n={n} reached degree {d} target {m}")
        for name,c in (("den",Q),("num",P)):
            fl=poly(c).factor_list()
            print("  ",name,"lc",fl[0]," ".join(f"({f.as_expr()})^{e}" if len(f.as_expr().as_ordered_terms())<=12 else f"[deg {f.degree()}]^{e}" for f,e in fl[1]))
        # z_n in X for reference (T = X^h)
        z=[[1],[0,1]]
        for k in range(1,n+1):
            zp=[0]*(p*(len(z[k])-1)+1); zp[::p]=z[k]
            zpp=[0]*(p*p*(len(z[k-1])-1)+1); zpp[::p*p]=z[k-1]
            z.append(add(mul([0,1],zp,p),zpp,p))
