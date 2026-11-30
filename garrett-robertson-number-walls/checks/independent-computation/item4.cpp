#include "omega.hpp"
struct Mat{ Poly a,b,c,d; };
static Mat mm(const Mat&x,const Mat&y){ return { add(mul(x.a,y.a),mul(x.b,y.c)), add(mul(x.a,y.b),mul(x.b,y.d)), add(mul(x.c,y.a),mul(x.d,y.c)), add(mul(x.c,y.b),mul(x.d,y.d)) }; }
static bool meq(const Mat&x,const Mat&y){return x.a==y.a&&x.b==y.b&&x.c==y.c&&x.d==y.d;}
static Poly cube(const Poly&a){ // Frobenius computed by honest double multiplication
    return mul(mul(a,a),a); }
static Poly konst(int c){return mono(c,0);}
int main(int argc,char**argv){
    int NM= argc>1?atoi(argv[1]):12;
    // extra: independent check that mul agrees with schoolbook at a mid size
    {srand(99);Poly a(20000),b(17000);for(auto&x:a)x=rand()%3;for(auto&x:b)x=rand()%3;trim(a);trim(b);printf("NTT vs schoolbook size 20000x17000: %s\n",mul_ntt(a,b)==mul_school(a,b)?"OK":"FAIL");}
    int top=NM+1;
    vector<Poly> q(top+1),p(top+1),u(top+1);
    q[0]=konst(1); p[0]=Poly(); u[0]=konst(1);
    Poly Tm=mono(1,1);
    for(int n=0;n<top;n++){
        int eps=(n&1)?-1:1;
        Poly q2=mul(q[n],q[n]), q3=mul(q2,q[n]), p3=cube(p[n]);
        p[n+1]=q3;
        q[n+1]=add(sub(sub(mul(Tm,q3),mul(p[n],q2)),p3),scal(p[n],eps));
        u[n+1]=mul(p[n],sub(q2,konst(eps)));
    }
    bool all=true;
    auto N=[&](int n){return Mat{q[n],p[n],p[n],u[n]};};
    Mat G={scal(Tm,-1),konst(1),konst(1),Poly()};
    long t=0; vector<long>tt(top+1); for(int n=0;n<=top;n++){tt[n]=t;t=3*t+1;}
    for(int n=0;n<=top;n++){
        int eps=(n&1)?-1:1;
        Poly w=sub(sub(mul(q[n],q[n]),mul(p[n],p[n])),konst(eps));
        bool l1i = mul(w,w)==mul(mul(Tm,p[n]),cube(q[n]));
        bool l1ii = sub(mul(q[n],u[n]),mul(p[n],p[n]))==konst(eps);
        bool l2 = pdeg(q[n])==tt[n] && pdeg(p[n])<pdeg(q[n]);
        bool quart = true;
        { // p^4+p^2q^2-Tpq^3+q^4 = -1-eps(q^2-p^2)
          Poly q2=mul(q[n],q[n]),p2=mul(p[n],p[n]);
          Poly lhs=add(sub(add(mul(p2,p2),mul(p2,q2)),mul(mul(Tm,p[n]),mul(q2,q[n]))),mul(q2,q2));
          Poly rhs=sub(konst(-1),scal(sub(q2,p2),eps)); quart= lhs==rhs; }
        printf("n=%2d deg q=%7ld deg p=%7ld  L1(i):%s L1(ii):%s L2:%s L4-identity:%s",n,pdeg(q[n]),pdeg(p[n]),l1i?"OK":"FAIL",l1ii?"OK":"FAIL",l2?"OK":"FAIL",quart?"OK":"FAIL");
        all&=l1i&&l1ii&&l2&&quart;
        if(n>=1 && n<top){
            Mat prev3={cube(q[n-1]),cube(p[n-1]),cube(p[n-1]),cube(u[n-1])};
            Mat H=mm(mm(G,prev3),G);
            Mat R=mm(mm(N(n),H),N(n));
            bool l3=meq(R,N(n+1));
            // intermediate identities used inside the proof
            int e=(n-1)&1?-1:1, E=n&1?-1:1;
            Poly Q=q[n],P=p[n],U=u[n];
            bool i1 = H.b==scal(add(Q,U),-1) && H.c==H.b && H.d==P;
            bool i2 = sub(mul(H.a,H.d),mul(H.b,H.c))==konst(((n+1)&1)?-1:1) && E==-e;
            Poly Q2=mul(Q,Q);
            bool star = mul(P,q[n+1])==add(add(mul(Q2,Q2),scal(Q2,E)),konst(1));
            printf("  L3:%s H-entries:%s detH:%s (*):%s",l3?"OK":"FAIL",i1?"OK":"FAIL",i2?"OK":"FAIL",star?"OK":"FAIL");
            all&=l3&&i1&&i2&&star;
        }
        puts(""); fflush(stdout);
    }
    // n=0 degenerate: the unique X with N_1 = N_0 G X G N_0 is [[0,1],[1,0]]
    { Mat Nm={Poly(),konst(1),konst(1),Poly()}; Mat R=mm(mm(N(0),mm(mm(G,Nm),G)),N(0));
      printf("degenerate n=0 with N_{-1}:=[[0,1],[1,0]] (not claimed by Lemma 3): N_1 reproduced: %s ; det=-1=eps_{-1}\n",meq(R,N(1))?"yes":"no"); }
    // Lemma 4: M(Omega_n) = N_n by multiplying letters one at a time; also prefix and palindrome properties
    {
        vector<Word> Om(top+1); Om[0]={}; Om[1]={0};
        for(int n=2;n<=top;n++){ Word wd=Om[n-1]; wd.push_back(0x80); for(uint8_t c:Om[n-2])wd.push_back(c+1); wd.push_back(0x80); wd.insert(wd.end(),Om[n-1].begin(),Om[n-1].end()); Om[n]=wd; }
        int upto=std::min(top,11);
        for(int n=0;n<=upto;n++){
            Poly A=konst(1),B,C,D=konst(1); // [[A,B],[C,D]]
            for(uint8_t c:Om[n]){
                size_t k=pow3(c&0x7f); int s=(c&0x80)?2:1;
                auto step=[&](const Poly&x,const Poly&y){ // x*(s T^k) + y
                    Poly r(std::max(x.empty()?0:x.size()+k,y.size()),0);
                    for(size_t i=0;i<x.size();i++)r[i+k]=x[i]*s%3;
                    for(size_t i=0;i<y.size();i++)r[i]=(r[i]+y[i])%3; trim(r); return r; };
                Poly nA=step(A,B), nC=step(C,D); B=A; D=C; A=nA; C=nC;
            }
            bool ok=meq(Mat{A,B,C,D},N(n)); all&=ok;
            Word rev(Om[n].rbegin(),Om[n].rend());
            long sum=0; for(uint8_t c:Om[n]) sum+=pow3(c&0x7f);
            bool pre = n==0 || n==top || std::equal(Om[n].begin(),Om[n].end(),Om[n+1].begin());
            printf("Lemma 4: M(Omega_%d) [%zu letters] == N_%d : %s ; degree sum=t_n:%s ; palindrome:%s ; prefix of next:%s\n",n,Om[n].size(),n,ok?"OK":"FAIL",sum==tt[n]?"OK":"FAIL",rev==Om[n]?"yes":"no",pre?"yes":"no");
        }
    }
    // ||q_n alpha|| against the raw series: coefficient of T^{-j} of q_n alpha is sum_k q_n[k] a_{k+j-1}
    for(int n=0;n<=top;n++){
        size_t len=2*tt[n]+3; Poly arev(len); for(size_t i=0;i<len;i++)arev[i]=a_def(len-1-i); trim(arev);
        Poly pr=mul(q[n],arev); // coefficient index (len-1) - (j-1) + ... = sum_k q[k] a_{k+j-1} at index len-j
        auto co=[&](size_t j){size_t idx=len-j; return idx<pr.size()?(int)pr[idx]:0;};
        long first=-1; for(size_t j=1;j<=(size_t)tt[n]+2;j++) if(co(j)){first=j;break;}
        // polynomial part of q_n*alpha: coefficient of T^m (m>=0) is sum_k q[k] a_{k-m-1}
        Poly ar; { size_t L=tt[n]+1; Poly poly(L,0); Poly fa(L); for(size_t i=0;i<L;i++)fa[i]=a_def(i); trim(fa);
                   Poly qr(q[n].rbegin(),q[n].rend()); trim(qr); Poly c=mul(qr,fa); // c[s]=sum q[t-i] a_{s-i}
                   for(long m=0;m<tt[n];m++){ long s=tt[n]-m-1; poly[m]= s<(long)c.size()?c[s]:0; } trim(poly); ar=poly; }
        bool ok= first==tt[n]+1 && ar==p[n];
        printf("raw series: deg||q_%d alpha|| = -%ld (expected -%ld), polynomial part == p_n: %s -> %s\n",n,first,tt[n]+1,ar==p[n]?"yes":"no",ok?"OK":"FAIL"); all&=ok;
    }
    printf("ITEM4 overall: %s\n",all?"ALL OK":"SOMETHING FAILED");
}
