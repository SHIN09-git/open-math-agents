// Stress the optional binary64 guard with deliberately planted quotients.
// These synthetic linear equations do not encode A067599 solutions.
#define WIDE_NO_MAIN
#include "wide.cpp"
#include <array>
int main()try{
#ifndef BINARY_FILTER
    std::cout<<"portable exact loop; no vector guard enabled\n";
#else
    if(std::fegetround()!=FE_TONEAREST)throw std::logic_error("rounding");
    Z cap=1;
    for(int i=0;i<24;++i)cap*=10;
    --cap;
    U probes=0,lanes[8]{};
    std::array<I,8> qv{};
    U state=20261216;
    auto random=[&](){state=state*6364136223846793005ULL+1;return state;};
    for(I b=1;b<=9;++b)
    for(I q:{11u,13u,19u,31u,97u,101u,991u,10007u,99991u,999983u,9999991u,99999989u})
    for(U s:{21ULL,101ULL,1009ULL,99991ULL,9999991ULL,999999937ULL,
             9999999999ULL,100000000001ULL,999999999999ULL}){
        Z x=power(q,b,cap);
        if(x>cap || (cap/s+10)/x<21)continue;
        Z maximum=(cap/s+10)/x;
        for(int trial=0;trial<96;++trial){
            Z m=trial==0?Z(21):trial==1?maximum:
                    21+(Z(random())<<64|random())%(maximum-20);
            Z n=(m*x-10)*s;
            if(n>cap||n<2*q)throw std::logic_error("plant size");
            Z coeff=1+(Z(random())<<64|random())%((n-1)/q);
            Z first=n-coeff*q;
            if(!first||first+coeff*q!=n)throw std::logic_error("plant");
            unsigned lane=unsigned(probes%8);
            for(auto& v:qv)v=I(11+random()%99999977);
            qv[lane]=q;
            auto bits=mask8(qv.data(),b,_mm512_set1_pd(double(m)),
                            _mm512_set1_pd(double(first)),_mm512_set1_pd(double(coeff)));
            if(!(bits&(1u<<lane)))throw std::logic_error("lost true quotient");
            ++lanes[lane];++probes;
        }
    }
    std::cout<<"planted "<<probes<<" lanes";
    for(auto v:lanes)std::cout<<" "<<v;
    std::cout<<"\n";
#endif
    return !std::cout;
}catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
