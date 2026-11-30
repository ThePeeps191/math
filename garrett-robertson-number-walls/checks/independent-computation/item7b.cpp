// investigate the base-3 plateau: representatives of distinct windows, and first-difference indices
#include "omega.hpp"
#include <map>
#include <string>
int main(){
    const u64 LIM=3000000000ULL;
    vector<u64> h(LIM/64+2,0);
    { Word w=omega_prefix_atleast(LIM+5); u64 d=0; h[0]|=1; for(uint8_t c:w){d+=pow3(c&0x7f); if(d>=LIM)break; h[d>>6]|=1ULL<<(d&63);} }
    auto H=[&](u64 x){return (int)(h[x>>6]>>(x&63)&1);};
    for(int ell: {64,256,1024,4096,16384,65536}){
        std::map<std::string,std::pair<int,u64>> rep; u64 be=1; int emax=0; vector<size_t>cum;
        for(int e=0; be*(u64)ell<=LIM && be<=600000; e++,be*=3){
            for(u64 r=0;r<be;r++){ std::string w((ell+7)/8,0); u64 pos=r; for(int n=0;n<ell;n++,pos+=be) if(H(pos)) w[n>>3]|=1<<(n&7); rep.emplace(std::move(w),std::make_pair(e,r)); }
            emax=e; cum.push_back(rep.size());
        }
        printf("b=3 ell=%-6d depths 0..%d cumulative:",ell,emax); for(auto c:cum)printf(" %zu",c); puts("");
        if(ell==65536||ell==16384){
            vector<std::pair<int,u64>>R; for(auto&kv:rep)R.push_back(kv.second); std::sort(R.begin(),R.end());
            puts("  representatives (e, r) and, for each, the smallest window length separating it from every earlier one:");
            for(size_t i=0;i<R.size();i++){
                u64 bi=pow3(R[i].first); u64 need=0; int who=-1;
                for(size_t j=0;j<i;j++){ u64 bj=pow3(R[j].first); u64 n=0; while(n<(u64)ell && H(bi*n+R[i].second)==H(bj*n+R[j].second))n++; if(n+1>need){need=n+1;who=j;} }
                printf("    (e=%2d, r=%7llu)  r-t_e=%+lld  2r-3^e=%+lld  first separating index vs closest earlier (e=%d,r=%llu): n=%lld\n",R[i].first,(unsigned long long)R[i].second,(long long)R[i].second-(long long)((bi-1)/2),2*(long long)R[i].second-(long long)bi, who<0?-1:R[who].first, who<0?0ULL:(unsigned long long)R[who].second,(long long)need-1);
            }
        }
    }
}
