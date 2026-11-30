# (A) coefficients from the equation f = x(1-f^2)^2 over F_3 by fixed-point iteration
# (B) explicit digit formula: s_{2m+1} = (-1)^m * prod_i C(m_{i-1}+m_i, m_i) mod 3, m_{-1}=1 ; s_even = 0
# (C) coefficients via convergent p_n/q_n from the continued fraction (long division)
# (D) Hankel determinants H_N = det(s_{i+j+1}) by plain Gaussian elimination over F_3, compared with convergent degrees
import numpy as np, sys
from math import comb
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
N=6000
def mulser(a,b,n):
    m=1
    while m<2*n: m*=2
    return np.rint(np.fft.irfft(np.fft.rfft(a,m)*np.fft.rfft(b,m),m)[:n]).astype(np.int64)%3
def fixed_point(n):
    f=np.zeros(n,np.int64)
    L=1
    while True:
        L=min(2*L+2,n)
        for _ in range(L):                      # each pass fixes at least two more coefficients
            g=(-mulser(f[:L],f[:L],L))%3; g[0]=(g[0]+1)%3
            h=mulser(g,g,L)
            new=np.zeros(L,np.int64); new[1:]=h[:L-1]
            if np.array_equal(new,f[:L]): break
            f[:L]=new
        if L==n: return f
fa=fixed_point(N)
def s_formula(i):
    if i%2==0: return 0
    m=(i-1)//2; sign=(-1)**m; prev=1; val=1; x=m
    while x or prev:
        d=x%3
        if prev+d>=3: return 0
        val=val*comb(prev+d,d)%3
        prev=d; x//=3
    return (sign*val)%3
fb=np.array([s_formula(i) for i in range(N)])
print("A==B (digit formula vs equation), first",N,":",np.array_equal(fa,fb))
lag=[(((-1)**m)*comb(4*m+1,m))%3 for m in range(400)]
print("matches (-1)^m C(4m+1,m) for m<400:", all(fa[2*m+1]==lag[m] for m in range(400)))
# check quartic as series: with x=1/T the quartic x^4+x^2-Tx+1 becomes x*f^4+x*f^2-f+x=0
n=N; f=fa
f2=mulser(f,f,n); f4=mulser(f2,f2,n); s=(f4+f2)%3; s[0]=(s[0]+1)%3
lhs=np.zeros(n,np.int64); lhs[1:]=s[:n-1]; lhs=(lhs-f)%3
print("quartic residual zero to order",n,":",not lhs.any())
# (C) expand p_6/q_6
from mr import build, M
build(7)
q,p=M[7][0][0],M[7][1][0]
dq=len(q)-1
rev_q=q[::-1].copy(); rev_p=np.zeros(dq+1,np.int64); shift=dq-(len(p)-1); rev_p[shift:shift+len(p)]=p[::-1]
K=min(2*dq,N)
inv=np.zeros(K,np.int64); lead=int(rev_q[0]); linv=1 if lead==1 else 2
c=np.zeros(K,np.int64)
for k in range(K):
    t=(rev_p[k] if k<len(rev_p) else 0) - int(np.dot(rev_q[1:min(k,dq)+1], c[k-min(k,dq):k][::-1]))
    c[k]=(t*linv)%3
print("convergent p_7/q_7 (deg",dq,") agrees with series to order",K,":",np.array_equal(c[:K],fa[:K]))
# (D) independent Hankel determinants
def det3(A):
    A=A.copy()%3; n=len(A); det=1
    for col in range(n):
        nz=np.nonzero(A[col:,col])[0]
        if len(nz)==0: return 0
        r=col+nz[0]
        if r!=col: A[[col,r]]=A[[r,col]]; det=-det
        piv=int(A[col,col]); det*=piv; ipiv=1 if piv==1 else 2
        fac=(A[col+1:,col]*ipiv)%3
        rows=np.nonzero(fac)[0]
        if len(rows):
            A[col+1+rows,col:]=(A[col+1+rows,col:]-np.outer(fac[rows],A[col,col:]))%3
    return det%3
NH=420
H=[1]+[det3(np.array([[fb[i+j+1] for j in range(k)] for i in range(k)])) for k in range(1,NH+1)]
# convergent degrees from Omega
def omega(n):
    W=[[],[1]]
    for k in range(2,n+1): W.append(W[k-1]+[1]+[3*d for d in W[k-2]]+[1]+W[k-1])
    return W[n]
D={0}; t=0
for d in omega(8):
    t+=d; D.add(t)
nzset={k for k in range(NH+1) if H[k]!=0}
print("H_N != 0  <=>  N is a convergent degree, all N <=",NH,":", nzset=={d for d in D if d<=NH})
print("first normal indices:", sorted(nzset)[:30])
# gap bound d_{k+1}-d_k <= sqrt(2 d_k+1), checked on Omega_14
t=0; worst=0; ok=True
for d in omega(14):
    if t>=1 and d*d>2*t+1: ok=False
    if t>=1: worst=max(worst, d*d/(2*t+1))
    t+=d
print("gap bound holds along Omega_14 (total degree",t,"):",ok," max d^2/(2D+1) =",round(worst,4))
