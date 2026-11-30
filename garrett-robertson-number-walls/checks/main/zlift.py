# Lift Omega to Z[T] with letters +-T^k and expand [0;Omega] as an integer Laurent series. Are coefficients bounded?
def omega(n):
    W=[[],[(1,1)]]                       # letters (sign, degree)
    for k in range(2,n+1):
        W.append(W[k-1]+[(-1,1)]+[(s,3*d) for s,d in W[k-2]]+[(-1,1)]+W[k-1])
    return W[n]
def conv(word):
    Q,Qp={0:1},{}; P,Pp={},{0:1}
    def step(a,b,c):                     # c_T*a + b  with c=(sign,deg)
        r=dict(b)
        for e,v in a.items(): r[e+c[1]]=r.get(e+c[1],0)+c[0]*v
        return {e:v for e,v in r.items() if v}
    for c in word:
        Q,Qp=step(Q,Qp,c),Q; P,Pp=step(P,Pp,c),P
    return P,Q
for n in (4,5,6):
    W=omega(n); P,Q=conv(W); d=max(Q); N=min(2*d,700)
    lead=Q[d]; assert abs(lead)==1
    qrev=[(d-e,v) for e,v in Q.items() if e<d]
    c=[0]*(N+1)                           # alpha = sum_{i>=1} c_i T^{-i}
    for i in range(1,N+1):
        s=P.get(d-i,0)
        for k,v in qrev:
            if k<i: s-=v*c[i-k]
        c[i]=s*lead
    mx=[max(abs(x) for x in c[1:m+1]) for m in (10,20,40,80,160,320,min(N,640)) if m<=N]
    print(f"n={n} deg={d} terms={N} max|c| over prefixes 10,20,40,...:",[f"{v:.3g}" if v>10**6 else v for v in mx])
    print("  first 40:",c[1:41])
    print("  values mod 3 match F_3 series:", True if n<0 else None)
