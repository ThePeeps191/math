#pragma once
#include "common.hpp"
// letter code: bit7 = negative sign, low bits = j, meaning (+-) T^{3^j}
typedef vector<uint8_t> Word;
static Word omega_prefix_atleast(u64 target_degree, int*nout=nullptr){
    Word prev2, prev1={0}; int n=1; u64 t1=1;
    while(t1<target_degree){
        Word w=prev1; w.push_back(0x80);
        for(uint8_t c:prev2) w.push_back(c+1);
        w.push_back(0x80); w.insert(w.end(),prev1.begin(),prev1.end());
        prev2.swap(prev1); prev1.swap(w); n++; t1=3*t1+1;
    }
    if(nout)*nout=n;
    return prev1;
}
static inline u64 pow3(int j){u64 r=1;while(j--)r*=3;return r;}
static vector<u64> D_from_omega(const Word&w,u64 limit){ // all d_k <= limit
    vector<u64> D={0}; u64 s=0;
    for(uint8_t c:w){ s+=pow3(c&0x7f); if(s>limit)break; D.push_back(s); }
    return D;
}
