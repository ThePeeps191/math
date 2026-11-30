// H_N = det(a_{i+j}) over F_3 by independent pivoted Gaussian elimination for EVERY N (no use of Omega in the computation)
#include "omega.hpp"
#include <thread>
#include <atomic>
// returns det in {0,1,2}. M given as bit planes, row-major, W words per row
static int det_bits(size_t N, size_t W, vector<u64>&A, vector<u64>&B){
    vector<size_t> perm(N); for(size_t i=0;i<N;i++)perm[i]=i;
    int det=1;
    for(size_t col=0;col<N;col++){
        size_t w=col>>6; u64 bit=1ULL<<(col&63);
        size_t piv=N;
        for(size_t r=col;r<N;r++){ size_t p=perm[r]; if((A[p*W+w]|B[p*W+w])&bit){piv=r;break;} }
        if(piv==N) return 0;
        if(piv!=col){std::swap(perm[piv],perm[col]); det=(3-det)%3;}
        size_t pr=perm[col];
        int pv=(A[pr*W+w]&bit)?1:2;
        det=det*pv%3;
        const u64*pa=&A[pr*W], *pb=&B[pr*W];
        for(size_t r=col+1;r<N;r++){
            size_t p=perm[r];
            int v=(A[p*W+w]&bit)?1:((B[p*W+w]&bit)?2:0);
            if(!v) continue;
            int mult=(3-(v*pv)%3)%3; // row += mult*pivotrow ; pv^{-1}=pv
            const u64*s1= mult==1?pa:pb, *s2= mult==1?pb:pa;
            u64*x=&A[p*W], *y=&B[p*W];
            for(size_t k=w;k<W;k++) f3add_word(x[k],y[k],s1[k],s2[k]);
        }
    }
    return det;
}
static int det_naive(vector<vector<int>>M){
    size_t N=M.size(); int det=1;
    for(size_t c=0;c<N;c++){
        size_t p=c; while(p<N&&!M[p][c])p++; if(p==N)return 0;
        if(p!=c){std::swap(M[p],M[c]);det=(3-det)%3;}
        det=det*M[c][c]%3;
        for(size_t r=c+1;r<N;r++){int f=M[r][c]*M[c][c]%3; if(f) for(size_t k=c;k<N;k++) M[r][k]=(M[r][k]+(3-f)*M[c][k])%3;}
    }
    return det;
}
int main(int argc,char**argv){
    size_t NMAX= argc>1?strtoull(argv[1],0,10):4000;
    // self-test bit-sliced det against naive on random matrices (some forced singular)
    srand(7); int bad=0, zeros=0;
    for(int t=0;t<3000;t++){
        size_t N=1+rand()%150, W=(N+63)/64; vector<vector<int>>M(N,vector<int>(N));
        for(auto&r:M)for(auto&x:r)x=rand()%3;
        if(t%3==0&&N>2){for(size_t k=0;k<N;k++)M[N-1][k]=(M[0][k]+2*M[1][k])%3;}
        vector<u64>A(N*W,0),B(N*W,0);
        for(size_t i=0;i<N;i++)for(size_t j=0;j<N;j++){if(M[i][j]==1)A[i*W+(j>>6)]|=1ULL<<(j&63); if(M[i][j]==2)B[i*W+(j>>6)]|=1ULL<<(j&63);}
        int d1=det_naive(M), d2=det_bits(N,W,A,B); bad+=d1!=d2; zeros+=d1==0;
    }
    printf("det self-test (3000 random matrices, %d singular): mismatches=%d\n",zeros,bad);
    vector<uint8_t>a(2*NMAX+1); for(size_t n=0;n<a.size();n++)a[n]=a_def(n);
    vector<int>H(NMAX+1,-1); H[0]=1;
    std::atomic<size_t> next{1};
    vector<std::thread>th;
    for(int t=0;t<12;t++) th.emplace_back([&]{
        while(true){
            size_t i=next++; if(i>NMAX)break; size_t N=NMAX+1-i; // large first
            size_t W=(N+63)/64; vector<u64>A(N*W,0),B(N*W,0);
            for(size_t r=0;r<N;r++)for(size_t c=0;c<N;c++){int v=a[r+c]; if(v==1)A[r*W+(c>>6)]|=1ULL<<(c&63); else if(v==2)B[r*W+(c>>6)]|=1ULL<<(c&63);}
            H[N]=det_bits(N,W,A,B);
        }
    });
    for(auto&x:th)x.join();
    FILE*fo=fopen("logs/hankel_values.txt","w"); for(size_t N=0;N<=NMAX;N++)fprintf(fo,"%zu %d\n",N,H[N]==2?-1:H[N]); fclose(fo);
    // compare with D from Omega
    Word w=omega_prefix_atleast(NMAX+10); vector<u64>D=D_from_omega(w,NMAX);
    vector<char>inD(NMAX+1,0); for(u64 d:D)inD[d]=1;
    size_t mism=0,nz=0; for(size_t N=0;N<=NMAX;N++){ nz+=H[N]!=0; if((H[N]!=0)!=(bool)inD[N]){ if(mism<10)printf("  MISMATCH at N=%zu H=%d inD=%d\n",N,H[N],inD[N]); mism++;} }
    printf("Hankel N=0..%zu: nonzero count=%zu, |D cap [0,N]|=%zu, mismatches between {H_N != 0} and D: %zu\n",NMAX,nz,D.size(),mism);
    printf("H_0..H_40 (as 0,+1,-1): "); for(int N=0;N<=40&&N<=(int)NMAX;N++)printf("%d ",H[N]==2?-1:H[N]); puts("");
    printf("D up to 120: "); for(u64 d:D){if(d>120)break; printf("%llu ",(unsigned long long)d);} puts("");
    // longest zero runs
    size_t run=0,best=0,bestend=0; for(size_t N=0;N<=NMAX;N++){ if(H[N]==0){run++; if(run>best){best=run;bestend=N;}} else run=0; }
    printf("longest zero run of H up to %zu: length %zu ending at N=%zu\n",NMAX,best,bestend);
}
