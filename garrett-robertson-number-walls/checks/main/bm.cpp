// Linear-complexity profile (Berlekamp-Massey) over F_p of s_{2m+1} = (-1)^m C((p+1)m+(p-1)/2, m), s_even = 0.
// The distinct values of L(n) are the convergent degrees deg q_k of sum s_i T^{-i}.
#include <bits/stdc++.h>
using namespace std;
int p;
int C[64][64];
int lucas(long long a,long long b){ if(b<0||b>a) return 0; int r=1; while(a||b){int x=a%p,y=b%p; if(y>x) return 0; r=r*C[x][y]%p; a/=p;b/=p;} return r; }
int inv(int a){int r=1,e=p-2; while(e){if(e&1)r=r*a%p; a=a*a%p; e>>=1;} return r;}
int main(int argc,char**argv){
  p=atoi(argv[1]); int N=atoi(argv[2]);
  for(int i=0;i<p;i++){C[i][0]=1; for(int j=1;j<=i;j++) C[i][j]=(C[i-1][j-1]+(j<i?C[i-1][j]:0))%p;}
  vector<int> s(N,0); // s[0] is s_1
  for(long long m=0; 2*m<N; m++){ int v=lucas((p+1)*m+(p-1)/2, m); if(m&1) v=(p-v)%p; s[2*m]=v; }
  vector<int> Cc(N+1,0),B(N+1,0); Cc[0]=B[0]=1; int L=0,mm=1,b=1, lenC=1,lenB=1;
  vector<int> D={0};
  for(int n=0;n<N;n++){
    long long d=s[n]; for(int i=1;i<=L;i++) d+= (long long)Cc[i]*s[n-i];
    d%=p;
    if(d==0){mm++; continue;}
    vector<int> Tt(Cc.begin(),Cc.begin()+lenC); int lenT=lenC;
    int coef=(int)(d*inv(b)%p);
    for(int i=0;i<lenB && i+mm<=N;i++) Cc[i+mm]=(Cc[i+mm]+(p-coef)*B[i])%p;
    lenC=max(lenC,min(N+1,lenB+mm));
    if(2*L<=n){ L=n+1-L; fill(B.begin(),B.end(),0); copy(Tt.begin(),Tt.end(),B.begin()); lenB=lenT; b=d; mm=1; D.push_back(L);} else mm++;
  }
  // partial quotient degrees = successive differences of D
  int mx=0; printf("p=%d N=%d  #convergents=%zu  last degree=%d\n",p,N,D.size()-1,D.back());
  printf(" record partial-quotient degrees (degree g first starts after convergent degree D):\n");
  for(size_t k=0;k+1<D.size();k++){ int g=D[k+1]-D[k]; if(g>mx){mx=g; printf("   g=%d  D=%d  g^2/D=%.4f  g/D=%.5f\n",g,D[k], D[k]?(double)g*g/D[k]:0.0, D[k]?(double)g/D[k]:0.0);} }
  map<int,int> cnt; for(size_t k=0;k+1<D.size();k++) cnt[D[k+1]-D[k]]++;
  printf(" degree histogram:"); for(auto&kv:cnt) printf(" %d:%d",kv.first,kv.second); printf("\n");
  printf(" first partial quotient degrees:"); for(size_t k=0;k+1<D.size() && k<60;k++) printf(" %d",D[k+1]-D[k]); printf("\n");
}
