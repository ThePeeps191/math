# How the number of distinct 3-kernel elements (levels 0..E) grows with the compared prefix length L.
import numpy as np, hashlib
O=[[], [1]]
for n in range(2,19):
    O.append(O[n-1]+[1]+[3*e for e in O[n-2]]+[1]+O[n-1])
D=np.concatenate([[0],np.cumsum(np.array(O[-1],dtype=np.int64))])
top=int(D[-1]); h=np.zeros(top+1,dtype=np.uint8); h[D]=1
for E in (2,3,4,5,6):
    row=[]
    L=27
    while 3**E*L<=top:
        U=set()
        for e in range(E+1):
            be=3**e
            for r in range(be):
                U.add(hashlib.sha1(h[r:r+be*L:be].tobytes()).digest())
        row.append((L,len(U)))
        L*=3
    print("levels 0..%d"%E, "max elements",(3**(E+1)-1)//2, row)
