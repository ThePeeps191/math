# Check: for even M, row 0 has a maximal zero run of length s=(3^M+1)/2 ending at column n=2*3^M-1,
# and in column n the wall entries W(m,n)=det(a_{n+i-j}) vanish exactly for m=0..s-1 (W(s,n) != 0).
import numpy as np
from math import comb
def lucas(a,b):
    r=1
    while a or b:
        x,y=a%3,b%3
        if y>x: return 0
        r=r*comb(x,y)%3; a//=3; b//=3
    return r
def a(n): return 0 if n%2 else (lucas(4*(n//2)+1,n//2)*(-1)**(n//2))%3
def det3(A):
    A=A.copy()%3; n=len(A); det=1
    for c in range(n):
        nz=np.nonzero(A[c:,c])[0]
        if len(nz)==0: return 0
        r=c+nz[0]
        if r!=c: A[[c,r]]=A[[r,c]]; det=-det
        piv=int(A[c,c]); det*=piv
        fac=(A[c+1:,c]*(1 if piv==1 else 2))%3; rows=np.nonzero(fac)[0]
        if len(rows): A[c+1+rows,c:]=(A[c+1+rows,c:]-np.outer(fac[rows],A[c,c:]))%3
    return det%3
for M in (2,4,6):
    s=(3**M+1)//2; n=2*3**M-1; start=n-s+1
    run_ok = all(a(j)==0 for j in range(start,n+1)) and a(start-1)!=0 and a(n+1)!=0
    vals=[det3(np.array([[a(n+i-j) for j in range(m+1)] for i in range(m+1)])) for m in range(s+1)]
    first=next(i for i,v in enumerate(vals) if v)
    print(f"M={M}: s={s} column n={n}: maximal top-row run [{start},{n}] ok={run_ok}; first nonzero row in column = {first} (expect {s}); n==4*(s-1)+1: {n==4*(s-1)+1}")
