# pure Python, exact big integers. Membership / successor in D via D_n = D_{n-1} u (t_{n-1}+1+3D_{n-2}) u (2t_{n-1}+1+D_{n-1})
import sys
sys.setrecursionlimit(10000)
T=[0,1]
while len(T)<900: T.append(3*T[-1]+1)
def level(y):
    n=1
    while T[n]<y: n+=1
    return n
def mem_n(n,y):
    while True:
        if n==0: return y==0
        if n==1: return y in (0,1)
        a=T[n-1]
        if y<=a: n-=1
        elif y>=2*a+1: y-=2*a+1; n-=1
        else:
            z=y-a-1
            if z%3: return False
            y=z//3; n-=2
def mem(y): return mem_n(level(y),y)
def succ_n(n,y):
    if n<=1: assert 0<=y<=n; return y
    a=T[n-1]
    if y<=a: return succ_n(n-1,y)
    if y>=2*a+1: return 2*a+1+succ_n(n-1,y-2*a-1)
    z=y-a-1
    return a+1+3*succ_n(n-2,(z+2)//3)
def succ(y): return succ_n(level(y),y)

# 0. oracle against the data-verified D (dense Hankel file, N<=6000) and against the letter word up to 2*10^6
H=[int(l.split()[1]) for l in open('logs/hankel_values.txt')]
bad=sum((v!=0)!=mem(N) for N,v in enumerate(H))
print("oracle vs dense Hankel zero set N=0..%d: mismatches=%d"%(len(H)-1,bad))
def omega(n):
    w=[[],[0]]
    for k in range(2,n+1): w.append(w[k-1]+[0]+[j+1 for j in w[k-2]]+[0]+w[k-1])
    return w[n]
D={0};s=0
for j in omega(14):
    s+=3**j; D.add(s)
LIM=2_000_000
bad=0; prev=0
for y in range(LIM+1):
    if mem(y)!=(y in D): bad+=1
print("oracle membership vs letter-by-letter Omega for y<=%d: mismatches=%d"%(LIM,bad))
srt=sorted(x for x in D if x<=LIM+2000)
import bisect, random
bad=0
for _ in range(100000):
    y=random.randrange(LIM)
    if succ(y)!=srt[bisect.bisect_left(srt,y)]: bad+=1
print("oracle successor, 100000 random queries: mismatches=%d"%bad)

# 1. Lemma 7 contrapositive / final inequality of the proof, at huge scales
print("\nblock test: whenever [a b^m,(a+1) b^m) misses D (and a b^m>1) the proof asserts b^m < 2a")
for b in (2,3,4,5,6,7,9,10,12,27,81):
    A=3000
    Mmax=0
    while b**Mmax < 10**120: Mmax+=1
    viol=0; empties=0; worst=0.0; worstat=None; maxm=0
    for a in range(1,A+1):
        p=1
        for m in range(Mmax+1):
            lo=a*p
            if lo>1 and succ(lo)>=lo+p:
                empties+=1; maxm=max(maxm,m)
                ratio=p/(2*a)
                if ratio>worst: worst=ratio; worstat=(a,m)
                if not p<2*a: viol+=1
            p*=b
    print("  b=%-3d a=1..%d, m=0..%d (b^m up to ~1e120): empty blocks=%d, largest m with an empty block=%d, max b^m/(2a)=%.4f at (a,m)=%s, violations=%d"%(b,A,Mmax,empties,maxm,worst,worstat,viol))

# 2. explicit infinite family in the 3-kernel suggested by the data: K_e(n)=h(3^e n + r_e), r_e=(3^e+t_e)/2, e odd
def r_odd(e): return (3**e+T[e])//2
EM=121
fam=[(e,r_odd(e)) for e in range(1,EM+1,2)]
cands=set()
for k in range(1,EM+4,2):
    r=r_odd(k)
    for c in (r,3*r,9*r):
        for dd in range(-3,4):
            if c+dd>=0: cands.add(c+dd)
cands=sorted(cands)
vec=[]
for e,r in fam:
    p=3**e
    vec.append(tuple(mem(p*n+r) for n in cands))
pairs=0; fail=0
for i in range(len(fam)):
    for j in range(i):
        pairs+=1
        if vec[i]==vec[j]: fail+=1
print("\n3-kernel family e=1,3,..,%d (%d elements): pairs separated by an explicit index: %d of %d"%(EM,len(fam),pairs-fail,pairs))
print("  => lower bound on |3-kernel of h| (h = indicator of D) : %d"%len(set(vec)))
print("  distinct as 9-kernel too: same residues at depth e+1:", end=' ')
vec2=[tuple(mem(3**(e+1)*n+r) for n in cands) for e,r in fam]
print(len(set(vec2)),"distinct of",len(fam))
# witnesses for consecutive members (brute-force first difference where feasible, candidate index otherwise)
print("  first differing index between consecutive family members:")
for i in range(1,6):
    (e1,r1),(e2,r2)=fam[i-1],fam[i]
    n=0
    while mem(3**e1*n+r1)==mem(3**e2*n+r2): n+=1
    print("    e=%d vs e=%d : n=%d  (9*r_%d+1=%d, %s)"%(e1,e2,n,e1,9*r1+1,"equal" if n==9*r1+1 else "DIFFERENT"))

# 3. targeted: the long gaps themselves (first gap of each size 3^j), where empty aligned blocks are largest
print("\ntargeted block test at the first gap of size 3^j, j=1..80:")
firsts=[0]
for j in range(1,81): firsts.append(T[2*j]+1+3*firsts[-1])
gapbad=sum(1 for j in range(1,81) if not (mem(firsts[j]) and succ(firsts[j]+1)==firsts[j]+3**j))
print("  d_k=f_j in D and next element = f_j+3^j for all j:", "OK" if gapbad==0 else "FAIL %d"%gapbad, "; 2f_j-1 >= 9^j:", all(2*firsts[j]-1>=9**j for j in range(1,81)))
for b in (2,3,5,9,27):
    worst=0.0; bad=0
    for j in range(1,81):
        d=firsts[j]; g=3**j; m=0
        while True:
            p=b**(m+1); a=d//p+1
            if (a+1)*p<=d+g: m+=1
            else: break
        p=b**m; a=d//p+1
        if (a+1)*p<=d+g:
            if not p<2*a: bad+=1
            worst=max(worst,p/(2*a))
    print("  b=%-3d max over j of b^m/(2a) for the largest aligned empty block in that gap: %.4f ; violations=%d"%(b,worst,bad))
