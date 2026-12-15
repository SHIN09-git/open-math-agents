// Decimal prime/exponent fixed points; five factors p<q<r<s<t, last e>=3.
// Enumerate W=(q B R+r) C S+s by a linear congruence modulo p^a*t^e.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
namespace five3 {
using U=std::uint64_t;
using I=std::uint32_t;
using Z=__uint128_t;
using Signed=__int128_t;
constexpr int MAX=22241;
std::array<bool,MAX+1> crossed{};
std::vector<I> primes;
struct Counts {U tails=0,outer=0,classes=0,lifts=0,ordered=0,prime=0,hits=0;};
Counts count[12];
inline U scale(U p){U v=10;while(v<=p)v*=10;return v;}
inline I size(I a){return a<10?10:100;}
U inverse(U a,U n) {
    if(n<2 || n>=(U(1)<<63))throw std::logic_error("modulus");
    Signed x=0,y=1;
    U u=n,v=a%n;
    while(v) {
        U d=u/v,w=u%v;
        Signed t=x-d*y;
        x=y;y=t;u=v;v=w;
    }
    if(u!=1)throw std::logic_error("nonunit");
    if(x<0)x+=n;
    if(!(0<=x && x<n) || Z(U(x))*a%n!=1)throw std::logic_error("inverse");
    return U(x);
}
struct Map {
    U g,m,inv;
    Map(U h,U u):g(std::gcd(h,u)),m(h/g),inv(inverse(u/g,m)){}
    bool solve(Z n,U& out)const {
        if(n%g)return false;
        U v=U((n/g)%m);
        out=v?U(Z(m-v)*inv%m):0;
        return true;
    }
};
void sieve(){
    for(I p=2;p<=MAX;++p)if(!crossed[p]){
        primes.push_back(p);
        if(U(p)*p<=MAX)for(I j=p*p;j<=MAX;j+=p)crossed[j]=true;
    }
}
struct Domain {
    I e,t,p,a;
    U E,T,A,H;
    Counts& stats;
    Map single,double_digit;
    Domain(I e_,I t_,I p_,I a_,U code,U h)
      :e(e_),t(t_),p(p_),a(a_),E(size(e)),T(scale(t)),A(code),H(h),
       stats(count[e]),single(H,10*T*E),double_digit(H,100*T*E){}
    void widths(U Q,U R,U S){
        const U q0=std::max(U(p+1),Q/10),q1=std::min(U(t-3),Q-1);
        const U r0=std::max(q0+1,R/10),r1=std::min(U(t-2),R-1);
        const U s0=std::max(r0+1,S/10),s1=std::min(U(t-1),S-1);
        if(q0>q1||r0>r1||s0>s1)return;
        Z L=Z(A+1)*Q*R*S*T*E;
        Z qb=H;
        for(I b=1;b<=39;++b) {
            const U B=size(b);
            if(qb>(L*100*100-1)/(q0*r0*s0))break;
            qb*=q0;
            if(qb*r0*s0>=L*B*100)continue;
            Z rc=qb;
            for(I c=1;c<=39;++c) {
                const U C=size(c);
                if(rc>(L*B*100*10-1)/(r0*s0))break;
                rc*=r0;
                if(rc*s0>=L*B*C*10)continue;
                Z sd=rc;
                for(I d=1;d<=39;++d) {
                    const U D=size(d);
                    if(sd>(L*B*C*100-1)/s0)break;
                    sd*=s0;
                    if(sd>=L*B*C*D)continue;
                    ++stats.classes;
                    const Z n0=((((Z(A)*Q*B+b)*R*C+c)*S*D+d)*T+t)*E+e;
                    U key=0;
                    const auto& M=d<10?single:double_digit;
                    if(!M.solve(n0,key))continue;
                    const U low=(q0*B*R+r0)*C*S+s0;
                    const U high=(q1*B*R+r1)*C*S+s1;
                    if(key<low){
                        U step=1+(low-1-key)/M.m;
                        Z start=Z(step)*M.m+key;
                        if(start>high)continue;
                        key=U(start);
                    }
                    if(key>high)continue;
                    for(U w=key;;){
                        ++stats.lifts;
                        U y=w/(C*S),s=w%(C*S),q=y/(B*R),r=y%(B*R);
                        if(q>=q0 && q<=q1 && r>=r0 && r<=r1 && s>=s0 && s<=s1
                           && q<r && r<s) {
                            ++stats.ordered;
                            if(!crossed[q]&&!crossed[r]&&!crossed[s]){
                                ++stats.prime;
                                std::cout<<"lift "<<p<<" "<<a<<" "<<q<<" "<<b<<" "
                                         <<r<<" "<<c<<" "<<s<<" "<<d<<" "<<t<<" "<<e<<"\n";
                                Z n=n0+Z(D)*T*E*w;
                                if(n%H)throw std::logic_error("bad lift");
                                Z v=n/H;
                                bool ok=true;
                                for(I j=0;j<b&&ok;++j){if(v%q)ok=false;v/=q;}
                                for(I j=0;j<c&&ok;++j){if(v%r)ok=false;v/=r;}
                                for(I j=0;j<d&&ok;++j){if(v%s)ok=false;v/=s;}
                                if(ok && v==1){
                                    ++stats.hits;
                                    std::cout<<"hit "<<p<<" "<<a<<" "<<q<<" "<<b<<" "
                                             <<r<<" "<<c<<" "<<s<<" "<<d<<" "<<t<<" "<<e<<std::endl;
                                }
                            }
                        }
                        if(high-w<M.m)break;
                        w+=M.m;
                    }
                }
            }
        }
    }
    void run() {
        ++stats.outer;
        for(U Q=scale(p);Q<=T;Q*=10)for(U R=Q;R<=T;R*=10)
            for(U S=R;S<=T;S*=10)widths(Q,R,S);
    }
};
void scan(I tmin,I tmax,I first,I last) {
    for(I e=first;e<=last;++e){
        const U E=size(e);
        for(I t:primes){
            if(t<11||t<tmin||t>tmax)continue;
            U T=scale(t),lim=11*1000000*T*E;
            Z te=1;
            for(I j=0;j<e&&te<lim;++j)te*=t;
            if(te>=lim)continue;
            ++count[e].tails;
            for(I p:primes) {
                if(p+3>=t || (e%2==0&&p>2))break;
                if((p==2&&e%2!=0)||(p==5&&e%5!=0))continue;
                Z h=te;
                for(I a=1;a<=39;++a){
                    U A=p*size(a)+a;
                    h*=p;
                    if(h>=Z(p*100+40)*1000000*T*E)break;
                    if(h>=Z(A+1)*1000000*T*E)continue;
                    if(h>=(U(1)<<63))throw std::logic_error("wide H");
                    Domain(e,t,p,a,A,U(h)).run();
                }
            }
        }
        auto x=count[e];
        std::cout<<"e "<<e<<" tails "<<x.tails<<" outer "<<x.outer<<" classes "<<x.classes
                 <<" lifts "<<x.lifts<<" ordered "<<x.ordered<<" prime "<<x.prime
                 <<" hits "<<x.hits<<std::endl;
    }
}
} // namespace five3

#ifndef FIVE3_NO_MAIN
int main(int argc,char**argv) try {
    using namespace five3;
    sieve();
    I lo=11,hi=MAX,first=3,last=11;
    if(argc==5) {
        lo=std::stoul(argv[1]);hi=std::stoul(argv[2]);
        first=std::stoul(argv[3]);last=std::stoul(argv[4]);
    }else if(argc!=1)throw std::invalid_argument("usage: search [tmin tmax emin emax]");
    if(lo<11||lo>hi||hi>MAX||first<3||first>last||last>11)
        throw std::invalid_argument("range");
    scan(lo,hi,first,last);
    if(!std::cout)throw std::runtime_error("output");
    return 0;
}catch(const std::exception& err){std::cerr<<err.what()<<"\n";return 1;}
#endif
