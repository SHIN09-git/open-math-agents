// Independent terminal-prime coverage audit for cube.cpp.
// No need for SIMD; enumerate all prime t by an odd-only sieve,
// derive possible exponents a directly by the suffix congruence.
#include <algorithm>
#include <iostream>
#include <cstdint>
#include <vector>
#include <numeric>
using K=std::uint64_t;
using Z=__uint128_t;
constexpr K top=239791576;
K tails[24][10][40];
int main(){
    std::vector<bool> marked(top/2+1);
    K T=10,pi=1;
    int j=1;
    for(K t=3;t<=top;t+=2)if(!marked[t/2]){
        if(t*t<=top)for(K n=t*t;n<=top;n+=2*t)marked[n/2]=true;
        ++pi;
        if(t<11)continue;
        if(t>=T){T*=10;++j;}
        K z=10*T+10*t+2,U=100*T;
        int b=0;
        while(!(z&1)){z/=2;++b;}
        for(int a=2;a<=39;++a) {
            K m=K(1)<<a;
            if(a!=b && U%m!=0 && b<j+2)continue;
            K g=std::gcd(m,U);
            if((10*T+10*t+2)%g)continue;
            if(g==m && (U/g)%2==0 && ((10*T+10*t+2)/g)%2==0)continue;
            K A=(a<10?20:200)+a;
            Z h=Z(m)*t*t;
            if(h>10000*A*T&&h<10000000*(A+1)*T)
                ++tails[t/10000000][j][a];
        }
    }
    std::cout<<"prime_count "<<pi<<"\n";
    for(int k=0;k<24;++k)for(j=2;j<=9;++j)for(int a=2;a<=39;++a)
        if(tails[k][j][a])std::cout<<k<<" "<<j<<" "<<a<<" "<<tails[k][j][a]<<"\n";
    return !std::cout;
}
