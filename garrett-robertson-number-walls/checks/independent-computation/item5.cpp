#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cmath>
typedef unsigned long long u64;
static u64 P3[40];
static u64 k_=0,d_=0,viol=0,eq_=0; static int maxj=-1; static long double best=0; static u64 bestd=0,bestg=0;
static u64 firstpos[40], firstd[40];
static u64 eqd[64]; static int neq=0; static u64 eq_not_first=0;
static inline void emit(int j){
    // c_{k+1} has degree g, current d_k=d_
    u64 g=P3[j];
    bool isFirst = j>maxj;
    if(isFirst){maxj=j; firstpos[j]=k_+1; firstd[j]=d_;}
    if(d_>=1){
        unsigned __int128 g2=(unsigned __int128)g*g; unsigned __int128 rhs=2*(unsigned __int128)d_-1;
        if(g2>rhs){viol++; if(viol<5)printf("VIOLATION k=%llu d_k=%llu g=%llu\n",k_,d_,g);}
        if(g2==rhs){eq_++; if(neq<40)eqd[neq++]=d_; if(!isFirst && j>0)eq_not_first++;}
        if(j>=1){ long double r=(long double)g2/(long double)rhs; if(r>best){best=r;bestd=d_;bestg=g;} }
    }
    d_+=g; k_++;
}
static void gen(int n,int e){
    if(n==0)return; if(n==1){emit(e);return;}
    gen(n-1,e); emit(e); gen(n-2,e+1); emit(e); gen(n-1,e);
}
int main(int argc,char**argv){
    P3[0]=1; for(int i=1;i<40;i++)P3[i]=3*P3[i-1];
    int top= argc>1?atoi(argv[1]):24;
    // largest degree in Omega_n, by streaming each Omega_n separately
    for(int n=1;n<=top-2;n++){
        k_=d_=0; maxj=-1; u64 v0=viol; gen(n,0);
        u64 t=(P3[n]-1)/2;
        if(maxj!=(n-1)/2 || d_!=t) printf("Omega_%d: largest exponent %d (claimed %d), degree sum %llu (t_n=%llu)  MISMATCH\n",n,maxj,(n-1)/2,d_,t);
        (void)v0;
    }
    printf("largest degree of Omega_n = 3^floor((n-1)/2) and degree sum t_n checked for n=1..%d (mismatches would be listed above)\n",top-2);
    k_=d_=0; maxj=-1; viol=eq_=0; neq=0; eq_not_first=0; best=0;
    gen(top,0);
    printf("Lemma 5(b) along Omega_%d: letters=%llu, final d=%llu, violations=%llu, equality cases=%llu (of which not a first occurrence of a new degree, j>=1: %llu)\n",top,k_,d_,viol,eq_,eq_not_first);
    printf("equality at d_k = "); for(int i=0;i<neq;i++)printf("%llu ",eqd[i]); puts("");
    printf("max of g^2/(2d_k-1) over g>=3: %.12Lf at d_k=%llu g=%llu\n",best,bestd,bestg);
    for(int j=0;j<=maxj;j++){ printf("  first letter of degree 3^%d: position k+1=%llu, d_k=%llu, (9^j+1)/2=%llu\n",j,firstpos[j],firstd[j],(P3[2*j]+1)/2); }
}
