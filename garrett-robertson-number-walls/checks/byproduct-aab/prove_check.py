# Check every ingredient of the hand proof of AAB Conjectures 3.1 / 3.2 on random (A,C) with C | A.
import random
from aab import *
def M(word):
    X=[[[1],[]],[[],[1]]]
    for a in word:
        X=[[add(mul(X[0][0],a),X[0][1]), X[0][0]],[add(mul(X[1][0],a),X[1][1]), X[1][0]]]
    return X
def pw(a,k):
    r=[1]
    for _ in range(k): r=mul(r,a)
    return r
def rnd(d):
    return [random.randrange(3) for _ in range(d)]+[random.randrange(1,3)]
def run(which,A,C,LV):
    a_,c_=deg(A),deg(C)
    W=(words31 if which==1 else words32)(A,C,LV)
    Q=[[1]]; Pn=[[]]; N=[[[[1],[]],[[],[1]]]]; I=[None]
    for n in range(1,LV+1):
        q,p=Q[n-1],Pn[n-1]; q3,p3=pw(q,3),pw(p,3); A_q3=mul(A,q3)
        if which==1:
            inner=sub(A_q3,mul(C,p3))
            if n%2==1: Pt=q3; Qt=inner
            else:      Pt=smul(2,exdiv(q3,C)); Qt=smul(2,exdiv(inner,C))
            lam=[1] if (n-1)%2==0 else C                       # I_{n-1}
            P2=mul(Pt,Pt)
            if n%2==1: z=P2;                       R=mul(mul(p,p), sub(pw(q,4),lam))                     # kappa=1
            else:      z=smul(2,mul(C,P2));        R=smul(2,exdiv(mul(mul(p,p), sub(pw(q,4),lam)),C))    # kappa=-1/C
        else:
            inner=add(A_q3,p3)
            if n%2==1: Pt=q3; Qt=exdiv(inner,C)
            else:      Pt=mul(C,q3); Qt=inner
            Iprev=C if (n-1)%2==0 else [2]
            base=mul(mul(p,p), sub(mul(C,pw(q,4)),Iprev))
            P2=mul(Pt,Pt)
            if n%2==1: z=P2;           R=exdiv(base,C)
            else:      z=exdiv(P2,C);  R=base
        Q.append(Qt); Pn.append(Pt)
        Nn=[[mul(Qt,Qt), z],[P2,R]]
        N.append(Nn)
        # invariant
        if which==1:
            In=add(sub(pw(Qt,4), mul(A,mul(Pt,pw(Qt,3)))), mul(C,pw(Pt,4))); want=[1] if n%2==0 else C
        else:
            In=sub(sub(mul(C,pw(Qt,4)), mul(A,mul(Pt,pw(Qt,3)))), pw(Pt,4)); want=C if n%2==0 else [2]
        assert In==want, ("invariant",which,n)
        det=sub(mul(Nn[0][0],Nn[1][1]), mul(Nn[0][1],Nn[1][0]))
        assert det==([1] if n%2==0 else [2]), ("det",which,n)
        assert all(deg(x)>0 for x in W[n]), ("constant letter",which,n,[pstr(x) for x in W[n]][:12])
        assert len(W[n])%2==n%2
        assert M(W[n])==Nn, ("M(Omega_n) != N_n",which,n)
    return True
random.seed(int(11))
count={1:0,2:0}
for trial in range(220):
    which=1+trial%2
    c=random.choice([0,0,1,1,2,3]); 
    extra=random.choice([0,1,2] if which==1 else [1,2,3])
    C=rnd(c); A=mul(C,rnd(extra))
    if deg(A)<1: continue
    if which==2 and not deg(A)>deg(C): continue
    LV=6 if deg(A)<=2 else 5
    run(which,A,C,LV); count[which]+=1
print("random instances passed (M(Omega_n)=N_n, invariant, det, polynomial non-constant letters):",count)
for which in (1,2):
    run(which,[0,1],[1],7)
    run(which,[0,0,1],[0,1],7)
print("levels up to 7 also pass for (A,C)=(T,1),(T^2,T)")
