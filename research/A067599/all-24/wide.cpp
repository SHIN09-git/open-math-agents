#if defined(__AVX512F__) && defined(__AVX512DQ__) && !defined(PLAIN_INTEGER)
#include <immintrin.h>
#include <limits>
#include <cfenv>
#define BINARY_FILTER 1
#endif
// OEIS A067599, four or more distinct primes, exactly 24 digits; h(q)<=8.
// Search two final primes together by monotone endpoint cuts.
// GCC/Clang: g++ -std=c++17 -O3 wide.cpp -o wide
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
using I = std::uint32_t;
using U = std::uint64_t;
using Z = __uint128_t;
Z T[39], limit;
I D, c, part=0, parts=1; // digit limit, last exponent, optional partition
std::vector<I> primes;
std::string decimal(Z v) {
    if(!v)return "0";
    std::string s;
    for(;v;v/=10)s.push_back(char('0'+v%10));
    return std::string(s.rbegin(),s.rend());
}
I width(U x){I h=1;while(x>=T[h])++h;return h;}
Z power(U p,I e,Z cap) {
    Z v=1;
    for(I i=0;i<e;++i)if((v*=p)>cap)return cap+1;
    return v;
}
I index_of(I z){
    return I(std::lower_bound(primes.begin(),primes.end(),z)-primes.begin());
}
struct Stats {
    U prefixes=0,intervals=0,tests=0,hits=0;
} stats[14];
struct Prefix {
    I k=0,w=0,j=0;   // count, width, next prime index
    Z m=1,e=0;       // product and encoding
};

// Could a solution extend this prefix? Test every possible
// number of remaining fields against size and product constraints.
bool viable(const Prefix& x,I p,I h,I least) {
    I extra=width(c)-1;
    if(x.w+extra>D)return false;
    I many=(D-x.w-extra)/(h+1);
    if(many<least)return false;
    Z cap=limit/x.m;
    Z rep=power(p,c-1,cap);
    if(rep>cap)return false;
    Z size=power(p,least,cap/rep);
    if(size>cap/rep)return false;
    size*=rep;
    for(I t=least;t<=many;++t){
        bool again=(c==1 && x.m<=T[t]*(x.e+1));
        Z cost=again?p:rep;
        if((!again || size*p<=cap) && x.m*cost < (x.e+1)*T[2*t+extra])
            return true;
        size*=p;
        if(size>cap)return false;
    }
    return false;
}

// Inclusive lower boundary of a monotone predicate on [l,r].
template<class P> I first_true(I l,I r,P yes){
    if(yes(l))return l;
    if(!yes(r))return r+1;
    while(r-l>1){
        I q=l+(r-l)/2;
        if(yes(q))r=q;else l=q;
    }
    return r;
}

void record(const Prefix& x,I q,I b,I d,Z s,Z val) {
    if(s<=q||s<T[d-1]||s>=T[d]||val>limit)return;
    ++stats[x.k].hits;
    std::cout<<"integer "<<x.k<<" "<<decimal(x.m)<<" "<<decimal(x.e)
             <<" "<<q<<" "<<b<<" "<<decimal(s)<<" "<<c<<" "<<decimal(val)<<"\n";
}

#ifdef BINARY_FILTER
// The interval proof gives a lower denominator bound of 3*7*11-10.
// In these short ranges no correct integer quotient can be as far
// as 1/64 from its binary64 estimate. Recompute every survivor exactly.
inline unsigned mask8(const I* input,I b,__m512d x0,__m512d c0,__m512d c1) {
    auto q=_mm512_cvtepi32_pd(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(input)));
    auto denom=_mm512_mul_pd(x0,q);
    for(I k=1;k<b;++k)denom=_mm512_mul_pd(denom,q);
    denom=_mm512_sub_pd(denom,_mm512_set1_pd(10));
    auto num=_mm512_add_pd(c0,_mm512_mul_pd(c1,q));
    auto ratio=_mm512_div_pd(num,denom);
    auto nearest=_mm512_roundscale_pd(ratio,_MM_FROUND_TO_NEAREST_INT|_MM_FROUND_NO_EXC);
    auto diff=_mm512_abs_pd(_mm512_sub_pd(ratio,nearest));
    return _mm512_cmp_pd_mask(diff,_mm512_set1_pd(1./64),_CMP_LE_OQ);
}
#endif

// Final exponent c=1. The whole allowed interval of q is independent
// of the last width d (except possibly the check s>q).
void linear(const Prefix& x){
    auto& y=stats[x.k];
    const I start=primes[x.j];
    for(I h=width(start);h<=8 && x.w+2*h+2<=D;++h){
        const I a=std::max(start,I(T[h-1])),z=I(T[h])-1;
        Z ma=x.m;
        for(I b=1;b<=80;++b){
            const I t=width(b),B=I(T[t]);
            if(x.w+2*h+t+1>D)break;
            ma*=a;
            if(ma>=(x.e+1)*T[h]*B*100)break; // a>=11
            const Z A=x.e*T[h]*B+b;
            I l=a,u=z+1;
            if(b==1){
                if(x.m<=100*(x.e+1))continue;
                Z lo=(10*A+10)/(x.m-100)+1;
                Z hi=(100*A+9)/(x.m-1000);
                if(hi<a||lo>z||hi<lo)continue;
                l=I(std::max(Z(a),lo));
                u=I(std::min(Z(z),hi))+1;
            } else {
                l=first_true(a,z,[&](I q){
                    Z v=(10*(A+Z(B)*q)+10)/x.m;
                    return power(q,b,v)>v;
                });
                u=first_true(a,z,[&](I q){
                    Z v=(100*(A+Z(B)*q)+9)/x.m;
                    return power(q,b,v)>v;
                });
            }
            if(l>=u)continue;
            I i=index_of(l),j=index_of(u);
            if(i>=j)continue;
            Z scale=T[D-x.w-h-t];
            for(I d=D-x.w-h-t-1;x.w+h+t+d+1<=D;++d,scale*=10){
                ++y.intervals;
                y.tests+=j-i;
                const Z constant=A*scale+1,coeff=B*scale;
#ifdef BINARY_FILTER
                if(b<=9 && d<=12 && j-i>=16){
                    const auto m0=_mm512_set1_pd(double(x.m));
                    const auto c0=_mm512_set1_pd(double(constant));
                    const auto c1=_mm512_set1_pd(double(coeff));
                    I it=i;
                    for(;it+8<=j;it+=8){
                        auto bits=mask8(primes.data()+it,b,m0,c0,c1);
                        while(bits){
                            I q=primes[it+__builtin_ctz(bits)];
                            bits&=bits-1;
                            Z v=x.m;
                            for(I k=0;k<b;++k)v*=q;
                            const Z den=v-10,num=constant+coeff*q;
                            if(num%den==0) {
                                Z s=num/den;
                                record(x,q,b,d,s,num+10*s);
                            }
                        }
                    }
                    for(;it<j;++it){
                        I q=primes[it];
                        Z v=x.m;
                        for(I k=0;k<b;++k)v*=q;
                        const Z den=v-10,num=constant+coeff*q;
                        if(num%den==0) {
                            Z s=num/den;
                            record(x,q,b,d,s,num+10*s);
                        }
                    }
                    continue;
                }
#endif
                if(b==1){
                    for(I it=i;it<j;++it){
                        const I q=primes[it];
                        const Z den=x.m*q-10,num=constant+coeff*q;
                        if(num%den==0) {
                            Z s=num/den;
                            record(x,q,b,d,s,num+10*s);
                        }
                    }
                } else {
                    for(I it=i;it<j;++it){
                        const I q=primes[it];
                        Z v=x.m;
                        for(I t0=0;t0<b;++t0)v*=q;
                        const Z den=v-10,num=constant+coeff*q;
                        if(num%den==0){
                            Z s=num/den;
                            record(x,q,b,d,s,num+10*s);
                        }
                    }
                }
            }
        }
    }
}

// Final exponent c>=2. For q in the candidate interval, solve the
// strictly monotone last-prime equation, without testing primality.
void repeated(const Prefix& x){
    auto& y=stats[x.k];
    const I start=primes[x.j],tlast=width(c),R=I(T[tlast]);
    const bool want5=(c%5==0 && x.m%5!=0);
    if(want5 && start>5)return;
    for(I h=width(start);h<=8 && x.w+2*h+1+tlast<=D;++h){
        const I a=std::max(start,I(T[h-1])),z=I(T[h])-1;
        Z ma=x.m;
        for(I b=1;b<=80;++b){
            const I t=width(b),B=I(T[t]);
            if(x.w+2*h+t+tlast>D)break;
            ma*=a;
            if(power(a+1,c,limit/ma)>limit/ma)break;
            const Z A=x.e*T[h]*B+b;
            for(I d=D-x.w-h-t-tlast;x.w+h+t+d+tlast<=D;++d){
                if(T[d-1]>limit/ma || power(U(T[d-1]),c,limit/ma)>limit/ma)
                    break;
                const U low=U(T[d-1]),high=U(T[d])-1;
                I right=I(std::min(U(z),high-1));
                if(a>right)continue;
                const Z coeff=T[d]*R*B,constant=T[d]*R*A+c;
                // For fixed q compare m*q^b*s^c with constant+coeff*q+R*s.
                Z top=power(high,c,limit);
                I l=first_true(a,right,[&](I q){
                    Z v=(constant+coeff*q+Z(R)*high-1)/top/x.m;
                    return power(q,b,v)>v;
                });
                if(l>right)continue;
                I u=first_true(a,right,[&](I q){
                    U lo=std::max(low,U(q)+1);
                    Z v=(constant+coeff*q+Z(R)*lo)/power(lo,c,limit)/x.m;
                    return power(q,b,v)>v;
                });
                if(l>=u)continue;
                I i=index_of(l),j=index_of(u);
                if(i>=j)continue;
                ++y.intervals;
                for(I it=i;it<j;++it){
                    const I q=primes[it];
                    if((q==5)!=want5)continue;
                    ++y.tests;
                    const U lo=std::max(low,U(q)+1);
                    Z m=x.m;
                    for(I r=0;r<b;++r)m*=q;
                    const Z k=constant+coeff*q;
                    U s=lo;
                    if(m>Z(R)*high){
                        Z rem=m-k%m;
                        if(rem%R || rem/R<lo || rem/R>high)continue;
                        s=U(rem/R);
                    }else{
                        U end=high;
                        while(s<end){
                            U mid=(s+end)/2;
                            Z v=(k+Z(R)*mid-1)/m;
                            if(power(mid,c,v)>v)end=mid;else s=mid+1;
                        }
                    }
                    Z val=k+Z(R)*s;
                    if(val%m==0 && power(s,c,val/m)==val/m)
                        record(x,q,b,d,s,val);
                }
            }
        }
    }
}

void walk(Prefix x){
    // The two-block prefix is unique. Unpartitioned runs have parts=1.
    if(x.k==2 && parts>1 && x.j<=1024) {
        U key=U(x.m)^U(x.e)*0x9e3779b97f4a7c15ULL;
        key=(key^(key>>30))*0xbf58476d1ce4e5b9ULL;
        key=(key^(key>>27))*0x94d049bb133111ebULL;
        if((key^(key>>31))%parts!=part)return;
    }
    ++stats[x.k].prefixes;
    if(x.k>=2){
        if(c==1)linear(x);
        else repeated(x);
    }
    I least=std::max(3,4-int(x.k));
    I stride=1;
    for(I j=x.j;j<primes.size();j+=stride){
        // The short second-prime list uses the original hash including
        // the exponent. Beyond it enumerate a residue class of indices.
        if(x.k==1 && parts>1 && j>=1024 && stride==1) {
            stride=parts;
            I phase=I((U(x.m)^U(x.e)*0x9e3779b97f4a7c15ULL)%parts);
            j+=(part+parts-(j+phase)%parts)%parts;
            if(j>=primes.size())break;
        }
        I p=primes[j],h=width(p);
        if(!viable(x,p,h,least))break;
        if(!x.k && c%2==0 && p>2)break;
        if((p==2 && c%2!=0)||(p==5 && c%5!=0))continue;
        if(p>5 && c%5==0 && x.m%5!=0)break;
        if(j+1>=primes.size())throw std::logic_error("sieve exhausted");
        Z m=x.m;
        for(I a=1;a<=80;++a){
            m*=p;
            if(m>limit/p/p)break;
            const I t=width(a);
            if(x.w+h+t+4>D)break;
            if(p==2) {
                // Since the last prime s is odd, v_2 is 1 iff this
                // final block is 2 modulo 4.
                if((a==1)!=((c+((c<10)?2:0))%4==2))continue;
            }
            Prefix next{x.k+1,x.w+h+t,j+1,m,(x.e*T[h]+p)*T[t]+a};
            if(viable(next,p,h,2))walk(next);
        }
    }
}

#ifndef WIDE_NO_MAIN
int main(int argc,char**argv) try {
#ifdef BINARY_FILTER
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST)throw std::logic_error("rounding mode");
#endif
    if(argc!=4 && argc!=6)
        throw std::invalid_argument("usage: wide digits c_min c_max [index parts]");
    if(argc==6){
        part=I(std::stoul(argv[4]));parts=I(std::stoul(argv[5]));
        if(part>=parts||parts>4096)throw std::invalid_argument("bad partition");
    }
    D=I(std::stoul(argv[1]));
    I a=I(std::stoul(argv[2])),b=I(std::stoul(argv[3]));
    if(D!=24 || a<1 || a>b || b>80)
        throw std::invalid_argument("digits 24; exponent 1..80");
    T[0]=1;
    for(I j=1;j<=38;++j)T[j]=10*T[j-1];
    limit=T[D]-1;
    I bound=I(T[8]);
    std::vector<bool> composite(bound);
    for(I i=2;i<bound;++i)if(!composite[i]){
        primes.push_back(i);
        if(U(i)*i<bound)for(I j=i*i;j<bound;j+=i)composite[j]=true;
    }
    std::cout<<"digits "<<D<<" sieve "<<bound<<" count "<<primes.size()<<" part "<<part<<" of "<<parts<<"\n";
    primes.push_back(bound);
    for(c=a;c<=b;++c){
        std::fill_n(stats,14,Stats{});
        walk({});
        U total=0,hits=0;
        for(I k=2;k<14;++k)if(stats[k].prefixes){
            const auto& y=stats[k];
            std::cout<<"c "<<c<<" fields "<<k+2<<" prefixes "<<y.prefixes
                     <<" intervals "<<y.intervals<<" tests "<<y.tests<<" hits "<<y.hits<<"\n";
            total+=y.tests; hits+=y.hits;
        }
        std::cout<<"summary "<<c<<" "<<total<<" "<<hits<<std::endl;
    }
    if(!std::cout)throw std::runtime_error("write");
    return 0;
} catch(const std::exception& e){
    std::cerr<<e.what()<<"\n";return 1;
}
#endif
