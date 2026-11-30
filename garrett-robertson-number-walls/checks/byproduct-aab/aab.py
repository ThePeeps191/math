# Test Conjectures 3.1 and 3.2 of Ayadi-Azaza-Beldi (arXiv:2010.11892) against the CF of the actual quartic root.
# Polynomials over F_3: python lists, low degree first.
import random, numpy as np
P=3
def trim(a):
    while a and a[-1]==0: a.pop()
    return a
def add(a,b):
    n=max(len(a),len(b)); return trim([((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%3 for i in range(n)])
def smul(c,a): return trim([(c*x)%3 for x in a])
def sub(a,b): return add(a,smul(2,b))
def mul(a,b):
    if not a or not b: return []
    if min(len(a),len(b))<40:
        r=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b): r[i+j]+=x*y
        return trim([v%3 for v in r])
    n=len(a)+len(b)-1; m=1
    while m<n: m*=2
    r=np.rint(np.fft.irfft(np.fft.rfft(np.array(a,float),m)*np.fft.rfft(np.array(b,float),m),m)[:n]).astype(np.int64)%3
    return trim([int(v) for v in r])
def pdivmod(a,b):
    a=a[:]; q=[0]*max(0,len(a)-len(b)+1); inv=1 if b[-1]==1 else 2
    nz=[(j,v) for j,v in enumerate(b) if v]
    for k in range(len(a)-len(b),-1,-1):
        c=(a[k+len(b)-1]*inv)%3
        if c:
            q[k]=c
            for j,v in nz: a[k+j]=(a[k+j]-c*v)%3
    return trim(q),trim(a)
def exdiv(a,b):
    q,r=pdivmod(a,b)
    if r: raise ValueError("inexact division")
    return q
def frob(a):
    if not a: return []
    r=[0]*(3*(len(a)-1)+1); r[::3]=a; return r
def deg(a): return len(a)-1
# series in x=1/T : f = alpha as list of coefficients of x^0.. (precision N)
def smulser(a,b,N):
    m=1
    while m<2*N: m*=2
    r=np.rint(np.fft.irfft(np.fft.rfft(a,m)*np.fft.rfft(b,m),m)[:N]).astype(np.int64)%3
    return r
def to_ser_over_xdeg(poly,d,N):          # poly(1/x) * x^d  as power series (d >= deg poly)
    s=np.zeros(N,np.int64)
    for i,c in enumerate(poly):
        if d-i<N: s[d-i]=c
    return s
def inv_ser(u,N):
    assert u[0]%3!=0
    v=np.zeros(N,np.int64); v[0]=1 if u[0]%3==1 else 2; L=1
    while L<N:
        L=min(2*L,N)
        e=smulser(u[:L],v[:L],L); e=(-e)%3; e[0]=(e[0]+2)%3
        v[:L]=smulser(v[:L],e,L)
    return v
def root(A,C,which,N):
    """root of negative degree of  E1: C^2 a^4+2C a^2 - A^2 a + 1  or E2: a^4 + C a^2 - A^2 a + C^2, as series in x."""
    A2=mul(A,A); da=deg(A2)
    Ainv=inv_ser(to_ser_over_xdeg(A2,da,N),N)        # 1/A^2 = x^{da} * Ainv
    shift=lambda s,k: np.concatenate([np.zeros(k,np.int64),s])[:N]
    def poly_times(poly,s):                          # poly(T)*s(x), assumes result has no negative x-powers
        d=deg(poly); full=smulser(to_ser_over_xdeg(poly,d,N+d),np.concatenate([s,np.zeros(d,np.int64)]),N+d)
        assert not full[:d].any(), "non-negative degree term"
        return full[d:]
    a=np.zeros(N,np.int64)
    for it in range(4*N):
        a2=smulser(a,a,N); a4=smulser(a2,a2,N)
        if which==1:   # a = (C^2 a^4 + 2C a^2 + 1)/A^2
            C2=mul(C,C)
            rest=np.zeros(N,np.int64)
            # divide each term by A^2 first so no positive powers of T appear
            def over_A2(poly,s):
                d=deg(poly)
                t=smulser(to_ser_over_xdeg(poly,d,N),smulser(s,Ainv,N),N)   # x^{-d} * ...
                k=da-d
                assert k>=0 or not t[:-k].any()
                return shift(t,k) if k>=0 else np.concatenate([t[-k:],np.zeros(-k,np.int64)])
            one=np.zeros(N,np.int64); one[0]=1
            new=(over_A2(C2,a4)+over_A2(smul(2,C),a2)+over_A2([1],one))%3
        else:          # a = (a^4 + C a^2 + C^2)/A^2
            def over_A2(poly,s):
                d=deg(poly)
                t=smulser(to_ser_over_xdeg(poly,d,N),smulser(s,Ainv,N),N)
                k=da-d
                assert k>=0 or not t[:-k].any()
                return shift(t,k) if k>=0 else np.concatenate([t[-k:],np.zeros(-k,np.int64)])
            one=np.zeros(N,np.int64); one[0]=1
            new=(over_A2([1],a4)+over_A2(C,a2)+over_A2(mul(C,C),one))%3
        if np.array_equal(new,a): return a
        a=new
    raise RuntimeError("no convergence")
def cf_from_series(a,count):
    N=len(a)
    num=trim([int(a[N-1-i]) for i in range(N-1)])    # alpha*T^{N-1}
    den=[0]*(N-1)+[1]
    out=[]; X,Y=den,num; total=0
    while Y and len(out)<count:
        q,r=pdivmod(X,Y); total+=deg(q)
        if 2*total>=N-3-deg(q): break
        out.append(q); X,Y=Y,r
    return out
def scale(num,den,w):                    # B=num/den : (B w1, w2/B, B w3, ...)
    out=[]
    for i,a in enumerate(w):
        if i%2==0: out.append(exdiv(mul(num,a),den))
        else: out.append(exdiv(mul(den,a),num))
    return out
def words31(A,C,levels):
    A2=mul(A,A); A2C=exdiv(A2,C); two=lambda a: smul(2,a)
    W={0:[],1:[A2],2:[A2,A2C,two(A2),two(A2C)]}
    for m in range(3,levels+1):
        fr=[frob(a) for a in W[m-2]]
        if m%2==1: W[m]=W[m-1]+[two(A2)]+scale([1],mul(C,C),fr)+[two(A2)]+W[m-1][::-1]
        else:      W[m]=W[m-1]+[A2C]+scale([1],smul(2,C),fr)+[two(A2)]+scale([1],smul(2,C),W[m-1])
    return W
def words32(A,C,levels):
    A2=mul(A,A); B=exdiv(A2,mul(C,C)); A2C=exdiv(A2,C); two=lambda a: smul(2,a)
    W={0:[],1:[B]}
    for m in range(2,levels+1):
        fr=[frob(a) for a in W[m-2]]
        if m%2==1: W[m]=W[m-1]+[two(B)]+scale(mul(C,C),[1],fr)+[two(B)]+W[m-1][::-1]
        else:      W[m]=W[m-1]+[two(A2C)]+scale(C,[1],fr)+[two(B)]+scale(C,[1],W[m-1])
    return W
def pstr(a):
    t=[("" if (c==1 and i) else str(c))+("T^%d"%i if i>1 else ("T" if i==1 else "")) for i,c in enumerate(a) if c]
    return "+".join(t[::-1]) or "0"
