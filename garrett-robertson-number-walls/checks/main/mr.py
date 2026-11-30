# Independent check (written from scratch) of the continued fraction of the Mills-Robbins quartic over F_3.
# Polynomials over F_3 are numpy int64 arrays, low degree first.
import numpy as np
P=3
def trim(a):
    nz=np.nonzero(a)[0]
    return a[:nz[-1]+1] if len(nz) else a[:0]
def add(a,b):
    n=max(len(a),len(b)); r=np.zeros(n,np.int64); r[:len(a)]+=a; r[:len(b)]+=b; return trim(r%P)
def neg(a): return (-a)%P
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    if len(a)==0 or len(b)==0: return np.zeros(0,np.int64)
    n=len(a)+len(b)-1; m=1
    while m<n: m*=2
    r=np.rint(np.fft.irfft(np.fft.rfft(a,m)*np.fft.rfft(b,m),m)[:n]).astype(np.int64)
    return trim(r%P)
def frob(a):               # a(T)^3 = a(T^3) over F_3
    if len(a)==0: return a
    r=np.zeros(3*(len(a)-1)+1,np.int64); r[::3]=a; return r
def mm(A,B):
    return [[add(mul(A[0][0],B[0][0]),mul(A[0][1],B[1][0])), add(mul(A[0][0],B[0][1]),mul(A[0][1],B[1][1]))],
            [add(mul(A[1][0],B[0][0]),mul(A[1][1],B[1][0])), add(mul(A[1][0],B[0][1]),mul(A[1][1],B[1][1]))]]
def mfrob(A): return [[frob(x) for x in r] for r in A]
T=np.array([0,1]); ONE=np.array([1]); Z=np.zeros(0,np.int64)
I=[[ONE,Z],[Z,ONE]]
G=[[neg(T),ONE],[ONE,Z]]       # quotient 2T = -T
A_T=[[T,ONE],[ONE,Z]]
M=[I,A_T]
def build(N):
    while len(M)<=N:
        n=len(M)
        M.append(mm(mm(mm(mm(M[n-1],G),mfrob(M[n-2])),G),M[n-1]))
    return M
def deg(a): return len(a)-1 if len(a) else -10**9
def E(p,q):   # q^4 * Poly(p/q) with Poly(x)=x^4+x^2-T x+1
    p2=mul(p,p); q2=mul(q,q)
    return add(add(mul(p2,p2),mul(p2,q2)), add(neg(mul(T,mul(p,mul(q,q2)))), mul(q2,q2)))
def pstr(a):
    t=[(f"{'' if c==1 and i else c}{'T^'+str(i) if i>1 else ('T' if i==1 else '')}") for i,c in enumerate(a) if c]
    return " + ".join(t[::-1]) if t else "0"
if __name__=="__main__":
    build(8)
    for n in range(1,9):
        q,p=M[n][0][0],M[n][1][0]; u=M[n][1][1]
        sym = np.array_equal(M[n][0][1],M[n][1][0])
        e=E(p,q)
        det=sub(mul(q,u),mul(p,p))
        print(f"n={n} deg q={deg(q)} expect {(3**n-1)//2} sym={sym} det={pstr(det)} deg E={deg(e)} 4degq-degE={4*deg(q)-deg(e)} terms(E)={np.count_nonzero(e)}")
        if n<=3: print("   p=",pstr(p),"\n   q=",pstr(q),"\n   E=",pstr(e))
