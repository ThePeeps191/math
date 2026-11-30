// lower bounds for |b-kernel|: number of pairwise distinct windows (x(b^e n + r))_{n<ell}, all e<=E, 0<=r<b^e
#include "omega.hpp"
#include <thread>
#include <atomic>
#include <unordered_set>
#include <string>
int main(){
    const u64 LIM=1000000000ULL;
    vector<u64> h(LIM/64+2,0), s(LIM/64+2,0);   // h = indicator of D (from Omega) ; s = indicator a_n != 0 (control)
    {   int nn; Word w=omega_prefix_atleast(LIM+5,&nn); u64 d=0,cnt=1; h[0]|=1;
        for(uint8_t c:w){ d+=pow3(c&0x7f); if(d>=LIM)break; h[d>>6]|=1ULL<<(d&63); cnt++; }
        printf("h generated up to %llu from Omega_%d: number of ones=%llu\n",(unsigned long long)LIM,nn,(unsigned long long)cnt);
        // independent regeneration by the set recursion D_n = D_{n-1} u (t_{n-1}+1+3 D_{n-2}) u (t_n - D_{n-1})
        vector<u64>Dp={0},Dc={0,1}; u64 tc=1;
        while(tc<LIM){ u64 tn=3*tc+1; vector<u64>Dn=Dc; for(u64 x:Dp)Dn.push_back(tc+1+3*x); for(size_t i=Dc.size();i-->0;)Dn.push_back(tn-Dc[i]);
            Dp.swap(Dc); Dc.swap(Dn); tc=tn; if(Dc.size()>60000000)break; }
        u64 c2=0,bad=0; for(u64 x:Dc){ if(x>=LIM)break; c2++; if(!(h[x>>6]>>(x&63)&1))bad++; }
        printf("cross-check with set recursion on D_n: ones=%llu, not-in-h=%llu -> %s\n",(unsigned long long)c2,(unsigned long long)bad,(c2==cnt&&!bad)?"OK":"FAIL");
        FILE*f=fopen("logs/hankel_values.txt","r"); int N,v; int mm=0,tot=0; while(fscanf(f,"%d %d",&N,&v)==2){tot++; mm+= ((v!=0)!=(bool)(h[N>>6]>>(N&63)&1));} fclose(f);
        printf("agreement with dense Hankel determinants N<%d: mismatches=%d\n",tot,mm);
    }
    {   vector<std::thread>th; for(int t=0;t<12;t++)th.emplace_back([&,t]{ u64 lo=(LIM/64)*t/12, hi= t==11? LIM/64 : (LIM/64)*(t+1)/12; for(u64 k=lo;k<hi;k++){u64 w=0; for(int j=0;j<64;j++) if(a_def(k*64+j)) w|=1ULL<<j; s[k]=w;} }); for(auto&x:th)x.join(); }
    auto run=[&](const char*name,const vector<u64>&x,u64 limit,u64 b,int ell,u64 maxwin){
        int W=(ell+63)/64; std::unordered_set<std::string> set;
        printf("%-9s b=%-2llu ell=%-5d :",name,(unsigned long long)b,ell);
        u64 be=1;
        for(int e=0;;e++){
            if(be*(u64)ell>limit || be>maxwin) break;
            vector<std::string> win(be);
            std::atomic<u64> nx{0}; vector<std::thread>th; int NT= be>1000?12:1;
            for(int t=0;t<NT;t++)th.emplace_back([&]{ while(true){u64 r0=nx.fetch_add(256); if(r0>=be)break; for(u64 r=r0;r<std::min(be,r0+256);r++){ vector<u64>w(W,0); u64 pos=r; for(int n=0;n<ell;n++,pos+=be) w[n>>6]|=((x[pos>>6]>>(pos&63))&1ULL)<<(n&63); win[r].assign((const char*)w.data(),W*8);} }});
            for(auto&q:th)q.join();
            for(auto&q:win)set.insert(std::move(q));
            printf(" e%d:%zu",e,set.size()); fflush(stdout);
            be*=b;
        }
        puts("");
    };
    puts("\ncumulative number of distinct windows over depths 0..e (each is a rigorous lower bound for the kernel size of the sequence sampled)");
    for(u64 b: {2ULL,3ULL,9ULL,27ULL}) for(int ell: {64,256,1024,4096}) run("h",h,LIM,b,ell,3000000);
    puts("\nsame, restricted to the prefix N<=10^6 on which h was verified directly from a_n by Berlekamp-Massey");
    for(u64 b: {2ULL,3ULL,9ULL,27ULL}) for(int ell: {64,256}) run("h(<=1e6)",h,1000000,b,ell,3000000);
    puts("\ncontrol: indicator of a_n != 0 (3-automatic)");
    for(u64 b: {3ULL,9ULL,27ULL,2ULL}) for(int ell: {64,1024}) run("supp(a)",s,(LIM/64)*64,b,ell,3000000);
}
