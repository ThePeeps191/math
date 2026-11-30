import numpy as np, itertools, sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from mr import *
build(6)
def solve_f3(cols, target):
    L=max(max(len(c) for c in cols),len(target))
    A=np.zeros((L,len(cols)+1),np.int64)
    for j,c in enumerate(cols): A[:len(c),j]=c
    A[:len(target),-1]=target
    A%=3; r=0; piv=[]
    for c in range(len(cols)):
        nz=np.nonzero(A[r:,c])[0]
        if len(nz)==0: continue
        k=r+nz[0]; A[[r,k]]=A[[k,r]]
        A[r]=(A[r]*(1 if A[r,c]==1 else 2))%3
        others=np.nonzero(A[:,c])[0]
        for i in others:
            if i!=r: A[i]=(A[i]-A[i,c]*A[r])%3
        piv.append(c); r+=1
        if r==L: break
    if np.any(A[r:,-1]): return None
    sol=[0]*len(cols)
    for i,c in enumerate(piv): sol[c]=int(A[i,-1])
    free=[c for c in range(len(cols)) if c not in piv]
    return sol, free
for n in range(1,7):
    q,p,u=M[n][0][0],M[n][1][0],M[n][1][1]
    names=["q2","p2","u2","pq","pu","qu","1"]
    cols=[mul(q,q),mul(p,p),mul(u,u),mul(p,q),mul(p,u),mul(q,u),ONE]
    names+= ["T.pq","T.pu","T.p2","T2.p2"]
    cols+=[mul(T,mul(p,q)),mul(T,mul(p,u)),mul(T,mul(p,p)),mul(mul(T,T),mul(p,p))]
    res=solve_f3(cols,E(p,q))
    if res is None: print(n,"E not in quadratic span")
    else:
        sol,free=res
        print(n,{names[i]:s for i,s in enumerate(sol) if s},"free:",[names[i] for i in free])
