# pure Python: Lemma 6 on random sequences (and degenerate small cases) over F_2, F_3, F_5
import random
def det(M,p):
    M=[r[:] for r in M]; n=len(M); d=1
    for c in range(n):
        piv=next((r for r in range(c,n) if M[r][c]%p),None)
        if piv is None: return 0
        if piv!=c: M[c],M[piv]=M[piv],M[c]; d=-d
        d=d*M[c][c]%p; inv=pow(M[c][c],p-2,p)
        for r in range(c+1,n):
            f=M[r][c]*inv%p
            if f:
                for k in range(c,n): M[r][k]=(M[r][k]-f*M[c][k])%p
    return d%p
def trim(a):
    while a and a[-1]==0: a.pop()
    return a
def divmod_(a,b,p):
    a=a[:]; q=[0]*max(len(a)-len(b)+1,0); inv=pow(b[-1],p-2,p)
    while len(a)>=len(b):
        c=a[-1]*inv%p; s=len(a)-len(b); q[s]=c
        for i,x in enumerate(b): a[s+i]=(a[s+i]-c*x)%p
        trim(a)
    return trim(q),a
random.seed(5); trials=0; bad=0
for p in (2,3,5):
    for t in range(1500):
        N=random.randrange(1,16)
        L=2*N+2
        sparse=t%3==0
        s=[(random.randrange(p) if (not sparse or random.random()<0.2) else 0) for _ in range(L)]  # s[i-1]=s_i
        A=trim([s[L-1-j] for j in range(L)]); Tm=[0]*L+[1]
        D={0}; d=0; r0,r1=Tm,A
        while r1 and d<=N:
            q,r=divmod_(r0,r1,p); d+=len(q)-1
            if d<=N: D.add(d)
            r0,r1=r1,r
        H={n for n in range(N+1) if n==0 or det([[s[i+j] for j in range(n)] for i in range(n)],p)}
        trials+=1; bad+= H!=D
print("Lemma 6 on %d random truncated series over F_2,F_3,F_5 (incl. sparse): mismatches=%d"%(trials,bad))
a=[1,0,1,0,0,0,2,0,1]
for n in range(0,5):
    print("  H_%d ="%n, 1 if n==0 else det([[a[i+j] for j in range(n)] for i in range(n)],3), end=';')
print(" D starts 0,1,2,3,4,5")
