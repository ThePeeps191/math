# Split the CF word of alpha (odd prime p) into Omega_n, middle word H_n, and show H_n = Y_n (Frobenius block) Y_n^R
import sys
from cfp import pq
def deg(q): return len(q)-1
def show(w,p):
    out=[]
    for q in w:
        out.append("".join(f"{'+' if (c<=p//2) else '-'}{'' if min(c,p-c)==1 else min(c,p-c)}t{'' if i==1 else i}" for i,c in enumerate(q) if c).lstrip('+'))
    return " ".join(out)
p=int(sys.argv[1]); levels=int(sys.argv[2])
t=[(p**n-1)//(p-1) for n in range(levels+1)]
W=pq(p,2*t[levels]+8,10**6)
def prefix(d):
    s=0
    for k,q in enumerate(W):
        s+=deg(q)
        if s==d: return k+1
        if s>d: return None
    return None
for n in range(1,levels+1):
    k=prefix(t[n]); print(f"Omega_{n}: letters={k} degree={t[n]} palindrome={k is not None and W[:k]==W[:k][::-1]}")
for n in range(1,levels):
    a,b=prefix(t[n]),prefix(t[n+1]); H=W[a:b-a]
    assert W[b-a:b]==W[:a]
    print(f"\nH_{n} ({len(H)} letters, degree {sum(map(deg,H))}):\n ",show(H,p))
    # look for Frobenius image of Omega_{n-1} in the centre of H_n
    if n>=2:
        k=prefix(t[n-1]); Fr=[]
        for q in W[:k]:
            r=[0]*(p*deg(q)+1)
            for i,c in enumerate(q): r[p*i]=c
            Fr.append(r)
        L=len(H); m=len(Fr)
        pos=[i for i in range(L-m+1) if H[i:i+m]==Fr]
        print(f"  Omega_{n-1}^(p) occurs in H_{n} at offsets {pos}; centred: {(L-m)%2==0 and (L-m)//2 in pos}")
        if (L-m)%2==0 and (L-m)//2 in pos:
            Y=H[:(L-m)//2]; print(f"  Y_{n} (degree {sum(map(deg,Y))}, expected {(p*(p-3)*t[n-1]+p-1)//2}):", show(Y,p))
