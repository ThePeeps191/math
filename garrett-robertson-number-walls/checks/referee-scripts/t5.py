# Union of 3-kernel prefixes across levels: if h were 3-automatic this union would stabilise.
import numpy as np
O=[[], [1]]
for n in range(2,19):
    O.append(O[n-1]+[1]+[3*e for e in O[n-2]]+[1]+O[n-1])
D=np.concatenate([[0],np.cumsum(np.array(O[-1],dtype=np.int64))])
top=int(D[-1]); h=np.zeros(top+1,dtype=np.uint8); h[D]=1
for L in (60,200,1000,3000):
    U=set(); line=[]
    for e in range(0,15):
        be=3**e
        if be*L>top: break
        S=set(h[r:r+be*L:be].tobytes() for r in range(be)); U|=S
        line.append((e,len(S),len(U)))
    print("L",L,line)
# identify the distinct kernel elements at level 7 vs 9 (residues and first nonzero positions)
for e in (4,6,8,10):
    be=3**e; L=1000; seen={}
    for r in range(be):
        s=h[r:r+be*L:be]
        seen.setdefault(s.tobytes(),[]).append(r)
    for k,v in seen.items():
        ones=np.nonzero(np.frombuffer(k,dtype=np.uint8))[0]
        print(e, "nres",len(v),"first res",v[:3], "ones count",len(ones), "first ones",ones[:12].tolist())
