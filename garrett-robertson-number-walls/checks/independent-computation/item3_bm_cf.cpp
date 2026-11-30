// (A) Berlekamp-Massey over F_3 on a_0,a_1,...   (B) Euclidean continued fraction of alpha=sum a_{i-1}T^{-i}
#include "omega.hpp"
#include <chrono>
typedef vector<u64> BV;
struct F3V{ BV a,b; void init(size_t W){a.assign(W,0);b.assign(W,0);} 
  int get(size_t i)const{return (a[i>>6]>>(i&63)&1)?1:((b[i>>6]>>(i&63)&1)?2:0);} 
  void set(size_t i,int v){u64 m=1ULL<<(i&63); a[i>>6]&=~m; b[i>>6]&=~m; if(v==1)a[i>>6]|=m; if(v==2)b[i>>6]|=m;} };
// x += mult * (y << sh), y has ylen significant bits
static void shift_add(F3V&x,const F3V&y,size_t ylen,size_t sh,int mult){
    size_t ws=sh>>6, bs=sh&63, yw=(ylen+63)/64; const u64*ya= mult==1?y.a.data():y.b.data(), *yb= mult==1?y.b.data():y.a.data();
    size_t W=x.a.size();
    for(size_t k=0;k<=yw && k+ws<W;k++){
        u64 la= k<yw?ya[k]:0, lb=k<yw?yb[k]:0, pa=0,pb=0;
        u64 za,zb;
        if(bs){ if(k){pa=ya[k-1]; pb=yb[k-1];} za=(la<<bs)|(pa>>(64-bs)); zb=(lb<<bs)|(pb>>(64-bs)); }
        else {za=la; zb=lb;}
        f3add_word(x.a[k+ws],x.b[k+ws],za,zb);
    }
}
int main(int argc,char**argv){
    u64 DLIM = argc>1?strtoull(argv[1],0,10):1000000;
    u64 CFD  = argc>2?strtoull(argv[2],0,10):500000;
    int gap=1; while(pow3(gap)*pow3(gap)<=2*DLIM)gap*=1,gap++; 
    u64 M=2*DLIM+2*pow3(gap)+10;
    auto t0=std::chrono::steady_clock::now();
    // ---------------- BM ----------------
    size_t W=M/64+3;
    F3V C,B,T,S; C.init(W);B.init(W);T.init(W);S.init(W+2); // S = reversed sequence: S[M-1-j]=s_j
    for(u64 j=0;j<M;j++) S.set(M-1-j,a_def(j));
    C.set(0,1);B.set(0,1);
    u64 L=0,m=1; int b=1; u64 Blen=1, Clen=1;
    vector<std::pair<u64,u64>> jumps; // (prefix length, new L)
    // checkpoints: connection polynomial the first time L reaches value t_k=(3^k-1)/2
    vector<std::pair<int,vector<uint8_t>>> snaps;
    auto snap=[&](u64 n){ // C is unique once prefix length n+1 >= 2L; take it at prefix length exactly 2L
        if(n+1!=2*L) return; u64 t=1; for(int k=1;k<=13;k++,t=3*t+1) if(L==t){ vector<uint8_t>c(L+1); for(u64 i=0;i<=L;i++)c[i]=C.get(i); snaps.push_back({k,c}); } };
    for(u64 n=0;n<M;n++){
        // d = sum_{i=0}^{L} C_i s_{n-i}  (terms with n-i<0 are absent)
        u64 off=M-1-n; size_t ow=off>>6, ob=off&63; size_t cw=L/64+1;
        long long acc=0;
        for(size_t k=0;k<cw;k++){
            u64 sa=S.a[ow+k]>>ob, sb=S.b[ow+k]>>ob;
            if(ob){sa|=S.a[ow+k+1]<<(64-ob); sb|=S.b[ow+k+1]<<(64-ob);}
            u64 ca=C.a[k], cb=C.b[k];
            acc+=__builtin_popcountll((ca&sa)|(cb&sb)); // products equal 1
            acc+=2*__builtin_popcountll((ca&sb)|(cb&sa)); // products equal 2
            if(ow+k+2>=S.a.size())break;
        }
        int d=acc%3;
        if(d==0){m++; snap(n); continue;}
        int coef=d*b%3;            // b^{-1}=b in F_3
        int mult=(3-coef)%3;       // C <- C - coef x^m B
        if(2*L<=n){
            T.a=C.a; T.b=C.b; u64 Tlen=Clen;
            shift_add(C,B,Blen,m,mult); Clen=std::max(Clen,Blen+m);
            L=n+1-L; B.a.swap(T.a); B.b.swap(T.b); Blen=Tlen; b=d; m=1;
            jumps.push_back({n+1,L});
        } else { shift_add(C,B,Blen,m,mult); Clen=std::max(Clen,Blen+m); m++; }
        snap(n);
    }
    double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
    printf("BM on %llu terms done in %.1fs; final L=%llu\n",(unsigned long long)M,sec,(unsigned long long)L);
    Word w=omega_prefix_atleast(2*DLIM); vector<u64>D=D_from_omega(w,2*DLIM);
    // BM theory: the values of L(n) are exactly the d_k, jump d_{k-1}->d_k at prefix length d_{k-1}+d_k
    size_t bad=0, cnt=0;
    for(size_t i=0;i<jumps.size() && jumps[i].second<=DLIM;i++){
        size_t k=i+1; cnt++;
        if(k>=D.size() || jumps[i].second!=D[k] || jumps[i].first!=D[k-1]+D[k]){ if(bad<5)printf("  BM mismatch at jump %zu: len=%llu L=%llu expected len=%llu L=%llu\n",k,(unsigned long long)jumps[i].first,(unsigned long long)jumps[i].second,(unsigned long long)(D[k-1]+D[k]),(unsigned long long)D[k]); bad++; }
    }
    size_t expect=D_from_omega(w,DLIM).size()-1;
    printf("BM: distinct nonzero values of linear complexity <= %llu: %zu ; |D cap [1,%llu]| = %zu ; mismatches (value AND jump position): %zu\n",(unsigned long long)DLIM,cnt,(unsigned long long)DLIM,expect,bad+(cnt!=expect));
    // check connection polynomials against q_n from the recursion of Section 2: C(x) = x^{t_n} q_n(1/x) / lead(q_n)
    {
        Poly q=mono(1,0), p=Poly(); int n=0;
        for(auto&sn:snaps){
            while(n<sn.first){
                Poly q2=mul(q,q), q3=mul(q2,q), p2=mul(p,p), p3=mul(p2,p); int eps=(n&1)?-1:1;
                Poly Tq3=mul(mono(1,1),q3);
                Poly nq=add(sub(sub(Tq3,mul(p,q2)),p3),scal(p,eps));
                p=q3; q=nq; n++;
            }
            long t=pdeg(q); bool ok= (size_t)t+1==sn.second.size();
            int lead=q.back();
            if(ok) for(long i=0;i<=t;i++) if(sn.second[i]!=q[t-i]*lead%3){ok=false;break;}
            printf("  BM connection polynomial at L=%ld equals reversed monic q_%d: %s\n",t,sn.first,ok?"OK":"FAIL");
        }
    }
    // ---------------- direct continued fraction by Euclid ----------------
    {
        auto t1=std::chrono::steady_clock::now();
        u64 P=2*CFD+2000; // alpha known to T^{-P}
        size_t Wd=(P+1)/64+2;
        F3V r0,r1; r0.init(Wd); r1.init(Wd);
        r0.set(P,1);
        for(u64 i=1;i<=P;i++){ int v=a_def(i-1); if(v) r1.set(P-i,v);} // A(T)=sum a_{i-1} T^{P-i}
        auto degf=[&](const F3V&x,long from)->long{ for(long k=from>>6;k>=0;k--){ u64 z=x.a[k]|x.b[k]; if(z) return k*64+63-__builtin_clzll(z);} return -1; };
        long d0=P, d1=degf(r1,P);
        Word wc=omega_prefix_atleast(CFD+2000);
        u64 dk=0; size_t k=0, mism=0, multi=0;
        while(d1>=0){
            // quotient r0 div r1
            vector<std::pair<int,long>> quo; long dr=d0; int lc=r1.get(d1);
            while(dr>=d1){
                int c=r0.get(dr)*lc%3; long sh=dr-d1; quo.push_back({c,sh});
                shift_add(r0,r1,d1+1,sh,(3-c)%3);
                if(r0.get(dr)!=0){puts("division bug");return 1;}
                dr=degf(r0,dr);
            }
            long dg=quo[0].second; if(dk+dg>CFD) break;
            dk+=dg;
            bool ok = quo.size()==1 && k<wc.size() && (u64)quo[0].second==pow3(wc[k]&0x7f) && quo[0].first==((wc[k]&0x80)?2:1);
            if(quo.size()!=1) multi++;
            if(!ok){ if(mism<5){printf("  CF mismatch at partial quotient %zu (d=%llu):",k+1,(unsigned long long)dk); for(auto&t:quo)printf(" %d*T^%ld",t.first,t.second); puts("");} mism++; }
            k++;
            std::swap(r0.a,r1.a); std::swap(r0.b,r1.b); d0=d1; d1=dr;
        }
        double s2=std::chrono::duration<double>(std::chrono::steady_clock::now()-t1).count();
        printf("direct CF of alpha from series (%llu terms): compared %zu partial quotients (all with d_k<=%llu, last d_k=%llu) with Omega, exact coefficient+degree; mismatches=%zu, non-monomial quotients=%zu (%.1fs)\n",(unsigned long long)P,k,(unsigned long long)CFD,(unsigned long long)dk,mism,multi,s2);
    }
}
