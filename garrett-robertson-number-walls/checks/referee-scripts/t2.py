# Omega_n words from the recursion (letters kept as (sign,coeffless degree)), compare partial degree sums to Hankel data
import subprocess, math
# letter = degree of c_k; every letter is -T^[3^j] or T^[3^j] (cubing a monomial c*T^e gives c*T^{3e} over F_3)
O=[[], [(1,1)]]
def cube(w): return [(c,3*e) for (c,e) in w]
for n in range(2,19):
    O.append(O[n-1]+[(-1,1)]+cube(O[n-2])+[(-1,1)]+O[n-1])
for n in range(len(O)):
    assert sum(e for c,e in O[n])==(3**n-1)//2, (n,sum(e for c,e in O[n]),(3**n-1)//2)
print("sum deg = t_n OK up to",len(O)-1, "len",len(O[-1]))
# prefix property
for n in range(1,len(O)-1): assert O[n+1][:len(O[n])]==O[n]
print("prefix OK")
W=O[-1]
D=[0]
for c,e in W: D.append(D[-1]+e)
out=subprocess.check_output(["./rank","a.txt"],stderr=subprocess.DEVNULL).decode().split('\n')[1].split()
H=set(map(int,out))
lim=2402
Dset={d for d in D if d<=lim}
print("compare up to",lim,"equal:",Dset==H, "sym diff", sorted(Dset^H)[:20], "count", len(H))
# Lemma 5(b)
worst=[]
viol=[]
for k in range(len(W)):
    d=D[k]
    if d>=1:
        e=W[k][1]
        if e*e>2*d-1: viol.append((k,d,e))
        worst.append(((e*e)/(2*d-1),k,d,e))
print("violations of 5(b):",len(viol),viol[:5])
worst.sort(reverse=True)
print("tightest:",worst[:8])
print("tight with e>1:",[w for w in worst if w[3]>1][:8])
# largest degree in Omega_n
for n in range(1,len(O)):
    assert max(e for c,e in O[n])==3**((n-1)//2)
print("max degree claim ok")
# first letter after prefix Omega_{2j}
for j in range(1,8):
    L=len(O[2*j]); print(j, "next letter after Omega_2j:",W[L], "first occurrence of deg 3^j at k+1 =", next(i for i,(c,e) in enumerate(W) if e==3**j)+1, "|Omega_2j|=",L,"t_2j=",(9**j-1)//2,"d at that k", D[next(i for i,(c,e) in enumerate(W) if e==3**j)])
