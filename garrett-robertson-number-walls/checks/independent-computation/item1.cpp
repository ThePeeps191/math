#include "common.hpp"
#include <chrono>
int main(int argc,char**argv){
    size_t M = argc>1 ? strtoull(argv[1],0,10) : 4000000;   // coefficients of x^0..x^{M-1}
    size_t S = argc>2 ? strtoull(argv[2],0,10) : 200000;    // order for the formula-free series solver
    // 0. sanity of NTT against schoolbook
    srand(12345);
    for(int t=0;t<50;t++){
        Poly a(100+rand()%3000), b(100+rand()%3000);
        for(auto&x:a)x=rand()%3; for(auto&x:b)x=rand()%3; trim(a);trim(b);
        if(mul_ntt(a,b)!=mul_school(a,b)){puts("NTT MISMATCH");return 1;}
    }
    puts("NTT = schoolbook on 50 random pairs: OK");
    // 1. f from Lucas
    Poly f(M,0); for(size_t n=0;n+1<M;n++) f[n+1]=a_def(n);
    Poly F=f; trim(F);
    auto cut=[&](Poly p){ if(p.size()>M)p.resize(M); trim(p); return p; };
    Poly g=cut(mul_ntt(F,F)), h=cut(mul_ntt(g,g));
    // x(1+g+h)
    Poly one=mono(1,0);
    Poly s=add(add(one,g),h); Poly rhs(1,0); rhs.insert(rhs.end(),s.begin(),s.end()); rhs.resize(M,0); trim(rhs);
    Poly lhs=F; lhs.resize(M,0); trim(lhs);
    printf("f == x(1+f^2+f^4) mod x^%zu : %s\n",M, lhs==rhs?"OK":"FAIL");
    // x(1-g)^2 literally
    Poly u=sub(one,g); Poly u2=cut(mul_ntt(u,u)); Poly rhs2(1,0); rhs2.insert(rhs2.end(),u2.begin(),u2.end()); rhs2.resize(M,0); trim(rhs2);
    printf("f == x(1-f^2)^2 mod x^%zu   : %s\n",M, lhs==rhs2?"OK":"FAIL");
    // quartic in T^{-1}: alpha = sum_{i>=1} a_{i-1} T^{-i};  coefficient of T^{-k} in alpha^4+alpha^2-T alpha+1
    {
        size_t K=M-2; // k=0..K-1
        auto coef=[&](const Poly&p,size_t i)->int{return i<p.size()?p[i]:0;};
        Poly al(M,0); for(size_t i=1;i<M;i++) al[i]=a_def(i-1);   // index = power of T^{-1}
        trim(al);
        Poly a2=cut(mul_ntt(al,al)), a4=cut(mul_ntt(a2,a2));
        size_t bad=0;
        for(size_t k=0;k<K;k++){ int v=(coef(a4,k)+coef(a2,k)+2*coef(al,k+1)+(k==0))%3; if(v){bad++; if(bad<5)printf(" quartic fails at T^-%zu\n",k);} }
        int top = coef(al,0); // coefficient of T^{+1} in -T alpha
        printf("quartic alpha^4+alpha^2-T alpha+1=0 up to T^-%zu : %s (coef of T^+1: %d)\n",K-1,(bad==0&&top==0)?"OK":"FAIL",top);
    }
    // 2. solve f = x(1+f^2+f^4) coefficient by coefficient, no binomials at all
    {
        auto t0=std::chrono::steady_clock::now();
        vector<int8_t> ff(S+1,0), gg(S+1,0), grev, frev;
        vector<int8_t> Fr(S+1,0), Gr(S+1,0); // reversed copies: Fr[S-i]=ff[i]
        auto dot=[&](const int8_t*x,const int8_t*y,size_t n)->int{
            u64 tot=0; size_t i=0;
            while(i<n){ size_t e=std::min(n,i+4096); int32_t acc=0; for(;i<e;i++) acc+= (int)x[i]*(int)y[i]; tot+=acc; }
            return (int)(tot%3);
        };
        size_t mism=0, first=0;
        // invariant: after step n we know ff[0..n+1]
        for(size_t n=0;n<S;n++){
            // gg[n] = sum_{i=0}^{n} ff[i] ff[n-i] ; ff[0]=0 so only ff[1..n-1] used
            int gn = n>=2 ? dot(&ff[0], &Fr[S-n], n+1) : 0;
            gg[n]=gn; Gr[S-n]=gn;
            int hn = n>=4 ? dot(&gg[0], &Gr[S-n], n+1) : 0;
            int v=((n==0)+gn+hn)%3;
            ff[n+1]=v; Fr[S-(n+1)]=v;
            if(v!=a_def(n)){ if(!mism)first=n; mism++; }
        }
        double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
        printf("formula-free series solver: a_0..a_%zu compared with Lucas definition: mismatches=%zu first=%zu  (%.1fs)\n",S-1,mism,first,sec);
    }
    // 3. Lemma 0' digit product formula, as its own claim
    {
        static const int C[3][3]={{1,0,0},{1,1,0},{1,2,1}};
        u64 LIM=20000000, bad=0;
        for(u64 m=0;m<LIM;m++){
            u64 x=m; int prev=1, v=1; int ds=0;
            while(x||prev){ int d=x%3; ds+=d; if(prev+d>2){v=0;break;} v=v*C[prev+d][d]%3; prev=d; x/=3; if(!x && prev==0) break; }
            if(v && (ds&1)) v=3-v;
            if(v!=a_def(2*m)) bad++;
        }
        printf("Lemma 0' carry/digit-product formula vs plain Lucas for m<%llu : mismatches=%llu\n",(unsigned long long)LIM,(unsigned long long)bad);
    }
    printf("first 30 a_n: "); for(int n=0;n<30;n++)printf("%d",a_def(n)); puts("");
}
