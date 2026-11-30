// Written from scratch for this verification.
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
#include <cassert>
using std::vector;
typedef uint64_t u64;

// ---- a_n straight from the definition, binomial by plain Lucas (digits of N=4m+1 and K=m) ----
static inline int a_def(u64 n){
    if(n&1) return 0;
    u64 m=n/2, N=4*m+1, K=m;
    static const int C[3][3]={{1,0,0},{1,1,0},{1,2,1}};   // C[n][k]
    int v=1;
    while(N||K){
        v=(v*C[N%3][K%3])%3;
        if(!v) return 0;
        N/=3; K/=3;
    }
    if(m&1) v=(3-v)%3;
    return v;
}

// ---- NTT convolution mod 998244353, used only to multiply F_3 polynomials exactly ----
namespace ntt{
    static const uint32_t P=998244353u, G=3u;
    static inline uint32_t mul(uint32_t a,uint32_t b){return (u64)a*b%P;}
    static uint32_t pw(uint32_t a,u64 e){uint32_t r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;}
    static void transform(vector<uint32_t>&a,bool inv){
        size_t n=a.size();
        for(size_t i=1,j=0;i<n;i++){size_t bit=n>>1;for(;j&bit;bit>>=1)j^=bit;j^=bit;if(i<j)std::swap(a[i],a[j]);}
        for(size_t len=2;len<=n;len<<=1){
            uint32_t w=pw(G,(P-1)/len); if(inv) w=pw(w,P-2);
            vector<uint32_t> tw(len/2); tw[0]=1; for(size_t i=1;i<len/2;i++) tw[i]=mul(tw[i-1],w);
            for(size_t i=0;i<n;i+=len) for(size_t j=0;j<len/2;j++){
                uint32_t u=a[i+j], v=mul(a[i+j+len/2],tw[j]);
                a[i+j]=u+v<P?u+v:u+v-P;
                a[i+j+len/2]=u>=v?u-v:u+P-v;
            }
        }
        if(inv){uint32_t ni=pw((uint32_t)n,P-2);for(auto&x:a)x=mul(x,ni);}
    }
}
typedef vector<uint8_t> Poly; // coefficients 0..2, index = degree, normalised (no trailing zeros)
static inline void trim(Poly&a){while(!a.empty()&&a.back()==0)a.pop_back();}
static Poly mul_school(const Poly&a,const Poly&b){
    if(a.empty()||b.empty()) return Poly();
    vector<u64> r(a.size()+b.size()-1,0);
    for(size_t i=0;i<a.size();i++) if(a[i]) for(size_t j=0;j<b.size();j++) r[i+j]+=a[i]*b[j];
    Poly c(r.size()); for(size_t i=0;i<r.size();i++)c[i]=r[i]%3; trim(c); return c;
}
static Poly mul_ntt(const Poly&a,const Poly&b){
    if(a.empty()||b.empty()) return Poly();
    size_t need=a.size()+b.size()-1, n=1; while(n<need)n<<=1;
    assert(n<=(1u<<23));
    assert((u64)std::min(a.size(),b.size())*4 < ntt::P);
    vector<uint32_t> A(n,0),B(n,0);
    for(size_t i=0;i<a.size();i++)A[i]=a[i];
    for(size_t i=0;i<b.size();i++)B[i]=b[i];
    ntt::transform(A,false); ntt::transform(B,false);
    for(size_t i=0;i<n;i++)A[i]=ntt::mul(A[i],B[i]);
    ntt::transform(A,true);
    Poly c(need); for(size_t i=0;i<need;i++)c[i]=A[i]%3; trim(c); return c;
}
static Poly mul(const Poly&a,const Poly&b){
    if(std::min(a.size(),b.size())<64) return mul_school(a,b);
    return mul_ntt(a,b);
}
static Poly add(const Poly&a,const Poly&b,int sb=1){ // a + sb*b
    Poly c(std::max(a.size(),b.size()),0);
    for(size_t i=0;i<c.size();i++){int x=i<a.size()?a[i]:0, y=i<b.size()?b[i]:0; c[i]=((x+sb*y)%3+3)%3;}
    trim(c); return c;
}
static Poly sub(const Poly&a,const Poly&b){return add(a,b,-1);}
static Poly scal(const Poly&a,int s){Poly c=a;for(auto&x:c)x=((x*s)%3+3)%3;trim(c);return c;}
static Poly mono(int coef,size_t deg){Poly c(deg+1,0);c[deg]=((coef%3)+3)%3;trim(c);return c;}
static inline long pdeg(const Poly&a){return (long)a.size()-1;} // -1 stands for -infinity

// ---- bit-sliced vectors over F_3: plane one[] marks entries equal to 1, plane two[] entries equal to 2 ----
static inline void f3add_word(u64&x1,u64&x2,u64 y1,u64 y2){
    u64 xz=~(x1|x2), yz=~(y1|y2);
    u64 z1=(x1&yz)|(y1&xz)|(x2&y2);
    u64 z2=(x2&yz)|(y2&xz)|(x1&y1);
    x1=z1; x2=z2;
}
