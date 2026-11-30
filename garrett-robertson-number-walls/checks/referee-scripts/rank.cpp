// Rank-profile elimination over F_3: leading k x k minor nonzero iff pivot columns of first k rows are exactly {0..k-1}.
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  ifstream in(argv[1]); string s; in>>s; int L=s.size();
  int M=(L+1)/2; // M x M Hankel
  vector<vector<unsigned char>> piv_rows; vector<int> piv_col; vector<int> col2row(M,-1);
  int mx=-1; bool dead=false; vector<int> nz; nz.push_back(0);
  vector<vector<unsigned char>> R; 
  for(int i=0;i<M;i++){
    vector<unsigned char> r(M); for(int j=0;j<M;j++) r[j]=s[i+j]-'0';
    int pc=-1;
    for(int j=0;j<M;j++){
      if(!r[j]) continue;
      if(col2row[j]>=0){ const vector<unsigned char>&p=R[col2row[j]]; int f=r[j]; // pivot normalized to 1
          for(int t=j;t<M;t++){ r[t]=(r[t]+(3-f)*p[t])%3; } }
      else { pc=j; break; }
    }
    if(pc<0){ fprintf(stderr,"row %d no pivot (truncation)\n",i); break; }
    if(r[pc]==2) for(int t=0;t<M;t++) r[t]=(2*r[t])%3;
    // continue reducing is unnecessary: pivot = leftmost column not reducible
    col2row[pc]=R.size(); R.push_back(r);
    mx=max(mx,pc);
    if(mx==i) nz.push_back(i+1);
  }
  printf("M=%d\n",M);
  for(int v:nz) printf("%d ",v); printf("\n");
}
