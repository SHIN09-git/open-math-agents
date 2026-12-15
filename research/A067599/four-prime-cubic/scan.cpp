// A067599, four primes, penultimate exponent 3.
// Build: g++ -std=c++17 -O3 scan.cpp -o scan
// Run: ./scan > reproduced.txt; compare to matches.txt
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using Z = __uint128_t;
constexpr unsigned BLOCK = 4096, LOG = 14;
constexpr U LIMIT = U(BLOCK)*BLOCK-1;

U scale(U p) {
    U s=10;
    while(s<=p) s*=10;
    return s;
}

struct Field { U p, exponent, power, encoded, scale; };
struct Entry { U value; int next; };
static Entry rows[BLOCK];
static int first[1u<<LOG];

inline U key(U t) {
    // Intentional wrap. Every hit is compared in full.
    return (t*11400714819323198485ULL)>>(64-LOG);
}

U scan(U J,U m,U p,U a,U q,U b,U r) {
    if(m>=(U(1)<<56) || m==0 || m%2==0 || m%5==0)
        throw std::logic_error("modulus");
    std::fill_n(first,1u<<LOG,-1);
    U ten=1;
    for(unsigned j=0;j<BLOCK;++j) {
        U value=m-ten, z=key(value);
        rows[j]={value,first[z]};
        first[z]=int(j);
        ten=ten*10%m;
    }
    U total=0, target=J;
    // ten = 10^BLOCK (mod m); seek J*10^(k*BLOCK) == -10^j.
    for(U k=1;k<=BLOCK;++k) {
        target=Z(target)*ten%m;
        for(int j=first[key(target)];j>=0;j=rows[j].next) {
            if(rows[j].value!=target) continue;
            U e=k*BLOCK-j-1;
            if(e>=2 && e<=LIMIT) {
                std::cout<<p<<" "<<a<<" "<<q<<" "<<b<<" "<<r<<" "
                         <<e<<" "<<J<<" "<<m<<"\n";
                ++total;
            }
        }
    }
    return total;
}

int main() {
    std::vector<std::vector<Field>> primes;
    for(U p=3;p<=3266;p+=2) {
        bool prime=(p!=5);
        for(U u=3;u*u<=p;u+=2) if(p%u==0) { prime=false; break; }
        if(!prime) continue;
        std::vector<Field> v;
        Z n=p;
        for(U i=1;i<=32;++i) {
            U S=scale(p)*scale(i);
            if(n<1000000*S) v.push_back({p,i,U(n),p*scale(i)+i,S});
            if(n>=1000000000000ULL) break;
            n*=p;
        }
        primes.push_back(v);
    }

    U count=0,total=0,matches=0,max_m=0,min_m=~U(0);
    for(const auto& V:primes) {
        U r=V[0].p;
        if(r<11 || 3*r*r>=32000000) continue;
        U z=r*r*r, R=r*10+3, S=scale(r)*10;
        for(const auto& W:primes) {
            if(W[0].p>=r) break;
            for(auto b:W) {
                if(b.exponent>20) continue;
                if(Z(3)*z*b.power>=Z(3200)*b.scale*S) continue;
                for(const auto& X:primes) {
                    if(X[0].p>=b.p) break;
                    for(auto a:X) {
                        U J=(a.encoded*b.scale+b.encoded)*S+R;
                        Z t=Z(a.power)*b.power*z-10;
                        if(t<=10*J || t>=Z(100)*J) continue;
                        U m=U(t);
                        ++total;
                        if(std::gcd(m,10*J)!=1) continue;
                        ++count;
                        max_m=std::max(max_m,m); min_m=std::min(min_m,m);
                        matches+=scan(J,m,a.p,a.exponent,b.p,b.exponent,r);
                    }
                }
            }
        }
    }
    std::cerr<<"before gcd "<<total<<" after "<<count<<" min "<<min_m
             <<" max "<<max_m<<" matches "<<matches<<"\n";
    if(!std::cout || count!=2112301 || total!=2246520 || matches!=63)
        throw std::logic_error("output or count check");
}
