from aab import *
T=[0,1]
cases=[("A=T,C=1",T,[1]),("A=T,C=2",T,[2]),("A=T,C=T",T,T),("A=T^2,C=T",[0,0,1],T),("A=T(T+1),C=T+1",mul(T,[1,1]),[1,1]),
       ("A=T^2+1,C=1",[1,0,1],[1]),("A=(T^2+1)(T+2),C=T^2+1",mul([1,0,1],[2,1]),[1,0,1]),("A=T^3+2T+1,C=2",[1,2,0,1],[2]),
       ("A=2T^2+T,C=2T",[0,1,2],[0,2])]
for which,words in ((1,words31),(2,words32)):
    print(f"===== Conjecture 3.{which} =====")
    for name,A,C in cases:
        try:
            W=words(A,C,5)
        except ValueError as e:
            print(name,": words not polynomial:",e); continue
        if which==2 and deg(A)<=deg(C): print(name,": skipped (need deg A > deg C for a root of negative degree)"); continue
        N=1500
        try: a=root(A,C,which,N)
        except AssertionError as e: print(name,": no root of negative degree:",e); continue
        cf=cf_from_series(a,10**6)
        best=0
        for lev in range(5,0,-1):
            w=W[lev]; k=min(len(w),len(cf))
            m=next((i for i in range(k) if cf[i]!=w[i]),k)
            best=max(best,m)
            if lev==5: first=(m,k,len(w))
        m,k,L=first
        print(f"{name}: CF terms computed={len(cf)}, |Omega_5|={L}, agree on first {m} of {k} comparable"+("  OK" if m==k else "  MISMATCH at index %d: cf=%s word=%s"%(m,pstr(cf[m]),pstr(W[5][m]))))
