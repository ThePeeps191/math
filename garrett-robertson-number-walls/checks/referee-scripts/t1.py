# End-to-end test that bypasses all lemmas: a_n from the binomial definition, H_N by elimination.
from math import comb
import sys
M = 2400
NMAX = 2*M+5
# exact binomials (python big ints), incremental to avoid recomputation
a = [0]*NMAX
for n in range(0, NMAX, 2):
    m = n//2
    a[n] = ((-1)**m * comb(4*m+1, m)) % 3

# Lemma 0' digit formula
def digit_formula(m):
    d=[]
    x=m
    while x: d.append(x%3); x//=3
    d = d + [0,0,0]
    val=1
    prev=1  # m_{-1}
    for i in range(len(d)):
        if prev + d[i] > 2: return 0
        val = (val*comb(prev+d[i], d[i]))%3
        prev=d[i]
    return (val*(-1)**sum(d))%3
bad=[m for m in range(NMAX//2) if digit_formula(m)!=a[2*m]]
print("digit formula mismatches:", len(bad), bad[:10])

# Lemma 0: series F = x(1-F^2)^2 mod 3, F = sum a_n x^{n+1}
L = 600
f=[0]*L
for i in range(1,L): f[i]=a[i-1]
def mul(u,v):
    r=[0]*L
    for i,ui in enumerate(u):
        if ui:
            for j in range(L-i):
                r[i+j]+=ui*v[j]
    return [c%3 for c in r]
f2=mul(f,f); f4=mul(f2,f2)
one=[0]*L; one[0]=1
s=[(one[i]+f2[i]+f4[i])%3 for i in range(L)]
rhs=[0]+s[:L-1]
print("Lemma0 ok up to deg",L-1, rhs==f)
open(sys.argv[1],'w').write(''.join(str(c) for c in a))
print("len a",len(a), a[:20])
