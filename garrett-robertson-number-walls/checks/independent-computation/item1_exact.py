# pure Python, exact integers
import math
def a_lucas(n):
    if n&1: return 0
    m=n//2; N=4*m+1; K=m; v=1
    while N or K:
        a,b=N%3,K%3
        if b>a: return 0
        v=v*math.comb(a,b)%3; N//=3; K//=3
    return v*(-1)**m%3
MMAX=4000
c=1  # C(4m+1,m) recomputed with math.comb each time
bad=0
for m in range(MMAX+1):
    ex=(-1)**m*math.comb(4*m+1,m)
    if ex%3!=a_lucas(2*m): bad+=1
    # Lagrange coefficient (-1)^m C(4m+2,m)/(2m+1) must be an integer congruent to a_{2m}
    q,r=divmod(math.comb(4*m+2,m),2*m+1)
    assert r==0
    if ((-1)**m*q)%3!=ex%3: bad+=1
    # identity C(4m+2,m)/(2m+1) = C(4m+1,m) - 3 C(4m+1,m-1)
    if q != math.comb(4*m+1,m) - 3*(math.comb(4*m+1,m-1) if m>0 else 0): bad+=1
print("exact big-integer checks m=0..%d, failures:"%MMAX, bad)
# Solve F = x(1-F^2)^2 over Z by direct recurrence, compare with Lagrange formula over Z
D=301
F=[0]*(D+1); G=[0]*(D+1); H=[0]*(D+1)
for n in range(D):
    G[n]=sum(F[i]*F[n-i] for i in range(n+1))
    H[n]=sum(G[i]*G[n-i] for i in range(n+1))
    F[n+1]=(n==0)-2*G[n]+H[n]
bad=0
for n in range(1,D+1):
    if n%2==0: bad+= F[n]!=0
    else:
        m=(n-1)//2
        bad+= F[n]!=(-1)**m*math.comb(4*m+2,m)//(2*m+1) and F[n]!=(-1)**m*(math.comb(4*m+2,m)//(2*m+1))
    bad+= F[n]%3!=a_lucas(n-1)
print("integer series F=x(1-F^2)^2 to x^%d vs Lagrange formula and mod-3 reduction, failures:"%D, bad)
print("a_0..a_8 =",[a_lucas(n) for n in range(9)], " H_1,H_2 data a0,a1,a2 =",a_lucas(0),a_lucas(1),a_lucas(2))
