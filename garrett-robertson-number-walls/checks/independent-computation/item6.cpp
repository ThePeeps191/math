// number wall W_{m,n} = det(T_S(n,m)), T_S(n,m)=(s_{n+j-i})_{0<=i,j<=m}  (Garrett-Robertson Def. 2.1/2.2), directly
#include "common.hpp"
#include <thread>
#include <atomic>
static int det_bits(size_t N, size_t W, vector<u64>&A, vector<u64>&B){
    vector<size_t> perm(N); for(size_t i=0;i<N;i++)perm[i]=i; int det=1;
    for(size_t col=0;col<N;col++){
        size_t w=col>>6; u64 bit=1ULL<<(col&63); size_t piv=N;
        for(size_t r=col;r<N;r++){ size_t p=perm[r]; if((A[p*W+w]|B[p*W+w])&bit){piv=r;break;} }
        if(piv==N) return 0;
        if(piv!=col){std::swap(perm[piv],perm[col]); det=(3-det)%3;}
        size_t pr=perm[col]; int pv=(A[pr*W+w]&bit)?1:2; det=det*pv%3;
        for(size_t r=col+1;r<N;r++){
            size_t p=perm[r]; int v=(A[p*W+w]&bit)?1:((B[p*W+w]&bit)?2:0); if(!v) continue;
            int mult=(3-(v*pv)%3)%3;
            for(size_t k=w;k<W;k++) f3add_word(A[p*W+k],B[p*W+k], mult==1?A[pr*W+k]:B[pr*W+k], mult==1?B[pr*W+k]:A[pr*W+k]);
        }
    }
    return det;
}
int main(){
    const int MM=400, NN=1400;   // rows 0..MM, columns n=m..NN
    vector<uint8_t>a(NN+MM+2); for(size_t i=0;i<a.size();i++)a[i]=a_def(i);
    auto sget=[&](long i,int shift)->int{ long j=i-shift; return j<0?0:a[j]; };
    // shift=0: s_i=a_i (i>=0);  shift=1: s_i=a_{i-1} (i>=1), the paper's Laurent-series indexing
    for(int shift=0;shift<=1;shift++){
        vector<vector<int>>Wl(MM+2,vector<int>(NN+2,-1));
        std::atomic<int>nx{0}; vector<std::thread>th;
        for(int t=0;t<12;t++)th.emplace_back([&]{ while(true){int m=MM-nx++; if(m<0)break; size_t N=m+1,W=(N+63)/64;
            for(int n=m+shift;n<=NN;n++){ vector<u64>A(N*W,0),B(N*W,0);
                for(size_t i=0;i<N;i++)for(size_t j=0;j<N;j++){int v=sget((long)n+(long)j-(long)i,shift); if(v==1)A[i*W+(j>>6)]|=1ULL<<(j&63); else if(v==2)B[i*W+(j>>6)]|=1ULL<<(j&63);}
                Wl[m][n]=det_bits(N,W,A,B); }}});
        for(auto&x:th)x.join();
        // H from the dense Hankel run
        vector<int>H; {FILE*f=fopen("logs/hankel_values.txt","r"); int N,v; while(fscanf(f,"%d %d",&N,&v)==2)H.push_back(v<0?2:v); fclose(f);}
        long diagbad=0,diagzero=0;
        for(int m=0;m<=MM;m++){ int n=m+shift; int sg=((long)m*(m+1)/2)&1; int expect= sg?(3-H[m+1])%3:H[m+1]; if(Wl[m][n]!=expect)diagbad++; diagzero+=Wl[m][n]==0; }
        printf("[s_i=a_{i-%d}] W_{m,m+%d} == (-1)^{m(m+1)/2} H_{m+1} for m=0..%d: mismatches=%ld (zeros on this diagonal: %ld)\n",shift,shift,MM,diagbad,diagzero);
        // Sylvester / frame identity
        long chk=0,bad=0,cells=0,zeros=0;
        auto get=[&](int m,int n)->int{ if(m==-1)return 1; return Wl[m][n]; };
        for(int m=0;m<=MM;m++)for(int n=m+shift;n<=NN;n++){cells++; zeros+=Wl[m][n]==0;}
        for(int m=0;m<MM;m++)for(int n=m+1+shift;n<NN;n++){
            int lhs=get(m,n)*get(m,n)%3, rhs=(get(m-1,n)*get(m+1,n)+get(m,n-1)*get(m,n+1))%3; chk++; bad+=lhs!=rhs; }
        printf("   computed %ld wall entries (%ld zeros); Sylvester identity W^2 = W_up W_down + W_left W_right checked at %ld points, failures=%ld\n",cells,zeros,chk,bad);
        // square window theorem on components wholly inside the computed trapezium
        vector<vector<char>>vis(MM+2,vector<char>(NN+2,0)); long windows=0,nonsq=0; int maxside=0;
        auto inside=[&](int m,int n){return m>=0&&m<=MM&&n>=m+shift&&n<=NN;};
        for(int m=0;m<=MM;m++)for(int n=m+shift;n<=NN;n++) if(!vis[m][n]&&Wl[m][n]==0){
            vector<std::pair<int,int>>st={{m,n}}; vis[m][n]=1; size_t cnt=0; int m0=m,m1=m,n0=n,n1=n; bool edge=false;
            while(!st.empty()){auto [x,y]=st.back();st.pop_back();cnt++; m0=std::min(m0,x);m1=std::max(m1,x);n0=std::min(n0,y);n1=std::max(n1,y);
                int dx[4]={1,-1,0,0},dy[4]={0,0,1,-1};
                for(int k=0;k<4;k++){int u=x+dx[k],v=y+dy[k]; if(u<0)continue; if(!inside(u,v)){edge=true;continue;} if(!vis[u][v]&&Wl[u][v]==0){vis[u][v]=1;st.push_back({u,v});}}}
            if(!edge){windows++; int hh=m1-m0+1,ww=n1-n0+1; if(hh!=ww||(size_t)hh*ww!=cnt)nonsq++; maxside=std::max(maxside,hh);}
        }
        printf("   interior zero windows: %ld, non-square: %ld, largest side: %d\n",windows,nonsq,maxside);
        if(shift==0){ FILE*f=fopen("logs/wall_corner.txt","w"); for(int m=0;m<=30;m++){ for(int n=0;n<=70;n++)fputc(n<m?' ':"012"[Wl[m][n]],f); fputc('\n',f);} fclose(f); }
    }
}
