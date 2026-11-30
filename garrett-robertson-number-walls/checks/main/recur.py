import numpy as np, sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from mr import *
from identity import solve_f3
build(8)
def ent(n): return M[n][0][0],M[n][1][0],M[n][1][1]
def sgn(a,e): return a if e==1 else neg(a)
print("--- test p_{n+1}=q_n^3 and q_{n+1}=T q^3 - p q^2 - p^3 + (-1)^n p")
for n in range(0,8):
    q,p,u=ent(n); q1,p1,u1=ent(n+1)
    q3=mul(mul(q,q),q); p3=mul(mul(p,p),p)
    rhs=add(add(sub(mul(T,q3),mul(p,mul(q,q))),neg(p3)), sgn(p,(-1)**n))
    print(n, np.array_equal(p1,q3), np.array_equal(q1,rhs))
def search(target_of_n, basis_of_n, names, ns):
    for n in ns:
        res=solve_f3(basis_of_n(n),target_of_n(n))
        if res is None: print(n,"none")
        else:
            sol,free=res; print(n,{names[i]:s for i,s in enumerate(sol) if s}, "nfree",len(free))
# u_{n+1} as a cubic form in level-n entries (plus linear terms)
print("--- u_{n+1} in terms of level n")
def basis(n):
    q,p,u=ent(n)
    mons=[mul(mul(a,b),c) for a,b,c in [(q,q,q),(q,q,p),(q,p,p),(p,p,p),(q,q,u),(p,p,u),(q,u,u),(p,u,u),(u,u,u),(q,p,u)]]
    lin=[q,p,u]
    return mons+[mul(T,m) for m in mons]+lin+[mul(T,x) for x in lin]
nm=["qqq","qqp","qpp","ppp","qqu","ppu","quu","puu","uuu","qpu"]
names=nm+["T."+x for x in nm]+["q","p","u","T.q","T.p","T.u"]
search(lambda n: ent(n+1)[2], basis, names, range(2,8))
