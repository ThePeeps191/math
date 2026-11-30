#include "common.hpp"
#include <map>
#include <array>
#include <set>
#include <tuple>
#include <thread>
#include <atomic>
int main(){
    // --- build 3-kernel from a SHORT prefix only (n < 3^12) ---
    const u64 PREFIX=531441; // 3^12
    vector<uint8_t> a(PREFIX); for(u64 n=0;n<PREFIX;n++)a[n]=a_def(n);
    struct K{u64 mod,r;};
    vector<K> st; vector<std::array<int,3>> tr;
    auto same=[&](K x,K y,u64&len)->bool{
        len=std::min((PREFIX-x.r+x.mod-1)/x.mod,(PREFIX-y.r+y.mod-1)/y.mod);
        for(u64 n=0;n<len;n++) if(a[x.mod*n+x.r]!=a[y.mod*n+y.r]) return false;
        return true;
    };
    st.push_back({1,0});
    u64 minlen=~0ULL;
    for(size_t i=0;i<st.size();i++){
        if(st.size()>200){puts("kernel not saturating");return 1;}
        std::array<int,3> t;
        for(int d=0;d<3;d++){
            K c={st[i].mod*3, st[i].r+(u64)d*st[i].mod};
            int found=-1; for(size_t j=0;j<st.size();j++){u64 len; if(same(c,st[j],len)){ if(found>=0){printf("ambiguous\n");return 1;} found=j; if(len<minlen)minlen=len;}}
            if(found<0){found=st.size(); st.push_back(c);} 
            t[d]=found;
        }
        tr.push_back(t);
    }
    printf("3-kernel (from first %llu terms): %zu elements; shortest comparison used for a merge: %llu terms\n",(unsigned long long)PREFIX,st.size(),(unsigned long long)minlen);
    size_t S=st.size();
    vector<int> out(S); for(size_t i=0;i<S;i++) out[i]=a[st[i].r];
    FILE*fo=fopen("automaton.txt","w");
    fprintf(fo,"DFAO for a_n over {0,1,2}=F_3. Input: base-3 digits of n, LEAST significant digit first. Start state q0.\n");
    fprintf(fo,"After all digits are read, a_n = out(state). Trailing high-order zeros do not change the output.\n");
    fprintf(fo,"Each state q represents the 3-kernel element n -> a_{3^k n + r}.\n\n");
    fprintf(fo,"state  (3^k, r)      out   d=0   d=1   d=2\n");
    for(size_t i=0;i<S;i++) fprintf(fo,"q%-4zu  (%llu,%llu)%*s %d     q%-3d  q%-3d  q%-3d\n",i,(unsigned long long)st[i].mod,(unsigned long long)st[i].r,(int)std::max(1,10-(int)(std::to_string(st[i].mod).size()+std::to_string(st[i].r).size())),"",out[i],tr[i][0],tr[i][1],tr[i][2]);
    fclose(fo);
    for(size_t i=0;i<S;i++) printf("q%zu (3^k=%llu,r=%llu) out=%d  -> q%d q%d q%d\n",i,(unsigned long long)st[i].mod,(unsigned long long)st[i].r,out[i],tr[i][0],tr[i][1],tr[i][2]);
    // padding invariance
    bool pad=true; for(size_t i=0;i<S;i++) pad&= out[tr[i][0]]==out[i];
    printf("leading-zero (high digit) invariance: %s\n",pad?"OK":"FAIL");
    // --- verify on a MUCH longer range [0, 3^18) against plain Lucas definition ---
    const u64 BIG=387420489ULL; // 3^18
    std::atomic<u64> mism{0};
    int NT=12; vector<std::thread> th;
    for(int t=0;t<NT;t++) th.emplace_back([&,t]{
        u64 lo=BIG*t/NT, hi=BIG*(t+1)/NT, m=0;
        for(u64 n=lo;n<hi;n++){ u64 x=n; int q=0; while(x){q=tr[q][x%3];x/=3;} if(out[q]!=a_def(n)) m++; }
        mism+=m;});
    for(auto&x:th)x.join();
    printf("DFAO vs Lucas definition for all n < 3^18 = %llu : mismatches=%llu\n",(unsigned long long)BIG,(unsigned long long)mism.load());
    // --- exact proof for ALL n: product with an automaton read off the definition ---
    // Reading digits of n LSD first: n=2m, so each digit of n and the carry c of doubling determine digit m_i of m:
    //   2 m_i + c = n_i + 3 c'  =>  m_i = 2(n_i - c) mod 3.
    // The binomial C(4m+1,m)=C(m+(3m+1),m) digits: 4m+1 = m + (3m+1) with digit i of 3m+1 = m_{i-1}, m_{-1}=1.
    // (carry-free -> Lucas product, otherwise 0 by Kummer). Parity of n = parity of digit sum.
    static const int C[3][3]={{1,0,0},{1,1,0},{1,2,1}};
    typedef std::tuple<int,int,int,int,int> L; // carry, prev m digit, value, sign parity of m, parity of n
    std::set<std::pair<int,L>> seen; vector<std::pair<int,L>> q;
    q.push_back({0,L(0,1,1,0,0)}); seen.insert(q[0]);
    u64 bad=0;
    for(size_t i=0;i<q.size();i++){
        int s=q[i].first; int c,p,v,sg,par; std::tie(c,p,v,sg,par)=q[i].second;
        // output of the definition automaton if the input ends here:
        int val=0;
        if(par==0){
            if(c!=0){puts("even n with nonzero carry: impossible state");return 1;}
            // remaining factor at the first position above the digits of m: C(p+0,0)=1
            val = v; if(sg&&val) val=3-val;
        }
        if(val!=out[s]) bad++;
        for(int d=0;d<3;d++){
            int mi=((2*(d-c))%3+3)%3; int c2=(2*mi+c-d)/3; assert((2*mi+c-d)%3==0);
            int v2 = (v==0||p+mi>2)?0: v*C[p+mi][mi]%3;
            L nx(c2,mi,v2,(sg+mi)&1,(par+d)&1);
            std::pair<int,L> y={tr[s][d],nx};
            if(!seen.count(y)){seen.insert(y);q.push_back(y);}
        }
    }
    printf("exact equivalence (product automaton, %zu reachable pairs): output disagreements=%llu\n",q.size(),(unsigned long long)bad);
    // minimality: Moore partition refinement
    vector<int> cls(S); for(size_t i=0;i<S;i++)cls[i]=out[i];
    while(true){
        std::map<std::array<int,4>,int> id; vector<int> nc(S);
        for(size_t i=0;i<S;i++){std::array<int,4> key={cls[i],cls[tr[i][0]],cls[tr[i][1]],cls[tr[i][2]]}; auto it=id.find(key); if(it==id.end()) it=id.emplace(key,id.size()).first; nc[i]=it->second;}
        std::set<int>o(cls.begin(),cls.end()); bool done= id.size()==o.size(); cls=nc; if(done){printf("Moore minimisation: %zu classes of %zu states\n",id.size(),S);break;}
    }
}
