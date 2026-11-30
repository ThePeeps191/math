# Sanity: 3-kernel and 2-kernel of h should keep growing; also test Lemma 7 conclusion (aligned zero blocks) on data.
import numpy as np
O=[[], [1]]
for n in range(2,19):
    O.append(O[n-1]+[1]+[3*e for e in O[n-2]]+[1]+O[n-1])
D=np.concatenate([[0],np.cumsum(np.array(O[-1],dtype=np.int64))])
top=int(D[-1])
h=np.zeros(top+1,dtype=np.uint8); h[D]=1
print("data up to",top)
for b in (2,3):
    for e in range(0,12 if b==3 else 18):
        be=b**e
        L=min(3000, top//be-1)
        if L<500: break
        S=set(h[r:r+be*L:be].tobytes() for r in range(be))
        print("base",b,"level",e,"distinct kernel sequences at this level:",len(S),"prefix",L)
# for fixed a, largest m such that [a 3^m,(a+1)3^m) avoids D
for b in (2,3,5):
    for a in range(1,13):
        hits=[m for m in range(40) if (a+1)*b**m<=top and not h[a*b**m:(a+1)*b**m].any()]
        print("b",b,"a",a,"zero aligned blocks at m=",hits, "bound b^m<2a:", all(b**m<2*a for m in hits))
