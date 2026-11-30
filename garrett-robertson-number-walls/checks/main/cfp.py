# Continued fraction (full partial quotients) over F_p of alpha = sum a_n T^{-n-1}, a_{2m}=(-1)^m C((p+1)m+(p-1)/2, m)
import sys
from math import comb
def lucas(a,b,p,tab):
    r=1
    while a or b:
        x,y=a%p,b%p
        if y>x: return 0
        r=r*tab[x][y]%p; a//=p; b//=p
    return r
def trim(a):
    while a and a[-1]==0: a.pop()
    return a
def divmod_poly(a,b,p):
    a=a[:]; q=[0]*max(0,len(a)-len(b)+1); inv=pow(b[-1],p-2,p)
    nzb=[(j,v) for j,v in enumerate(b) if v]
    for k in range(len(a)-len(b),-1,-1):
        c=a[k+len(b)-1]*inv%p
        if c:
            q[k]=c
            for j,v in nzb: a[k+j]=(a[k+j]-c*v)%p
    return trim(q), trim(a)
def pq(p,N,count):
    tab=[[comb(i,j)%p for j in range(p)] for i in range(p)]
    S=[0]*N                        # alpha*T^N, coefficient of T^{N-1-n} is a_n
    for n in range(0,N,2):
        m=n//2; v=lucas((p+1)*m+(p-1)//2,m,p,tab)
        S[N-1-n]=(-v if m&1 else v)%p
    num=trim(S); den=[0]*N+[1]
    out=[]; A,B=den,num; total=0
    while B and len(out)<count:
        q,r=divmod_poly(A,B,p); d=len(q)-1
        total+=d
        if 2*total>=N-2: break
        out.append(q); A,B=B,r
    return out
def show(q,p):
    return "+".join(f"{(c if c<=p//2 else c-p)}T^{i}" for i,c in enumerate(q) if c).replace("+-","-")
if __name__=="__main__":
    p=int(sys.argv[1]); N=int(sys.argv[2]); cnt=int(sys.argv[3])
    Q=pq(p,N,cnt)
    print("p",p,"partial quotients computed:",len(Q))
    print("all monomials:",all(sum(1 for c in q if c)==1 for q in Q))
    print(" ".join(show(q,p).replace("T^","t") for q in Q[:int(sys.argv[4])]))
