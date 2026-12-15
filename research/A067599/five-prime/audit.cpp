// Independent audit of five-prime terminal exponents e>=3.
// Recover the quotient z=N/(p^a*t^e) in a residue class modulo U/g.
// Broader lower limits and no parity exclusions are used. The recovered
// decimal middle fields are checked directly before testing the product.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <numeric>
namespace audit {
using K=std::uint64_t;
using Z=__uint128_t;
using I=std::int64_t;
constexpr int BOUND=22241;
K scale(K n){K v=10;while(v<=n)v*=10;return v;}
bool is_prime(K a){
    if(a<=1)return false;
    for(K i=2;i*i<=a;++i)if(a%i==0)return false;
    return true;
}
bool good[BOUND+1];
std::vector<K> primes;
struct Power {K code,mult,exp;};
std::vector<Power> powers[BOUND+1];
void prepare(){
    for(K p=2;p<=BOUND;++p){
        if(is_prime(p)) {good[p]=true;primes.push_back(p);}
        Z v=p;
        K P=scale(p);
        for(K a=1;a<=39&&v<Z(100000000)*P*100;++a,v*=p) {
            if(v<Z(100000000)*P*scale(a))
                powers[p].push_back({p*scale(a)+a,K(v),a});
        }
    }
}
I bezout(I a,I b,I& x,I& y){
    if(!b){x=1;y=0;return a;}
    I u=0,v=0,g=bezout(b,a%b,u,v);
    x=v;y=u-(a/b)*v;
    return g;
}
K inv(K a,K n){
    if(n==1)return 0;
    I x=0,y=0;
    if(bezout(a%n,n,x,y)!=1)throw std::logic_error("nonunit");
    K z=(x+I(n))%I(n);
    if(Z(a)*z%n!=1)throw std::logic_error("inverse");
    return z;
}
struct Residue {
    K gcd,mod,unit;
    Residue(K head,K scale){
        gcd=std::gcd(head,scale);
        mod=scale/gcd;
        unit=inv(head/gcd,mod);
    }
};
struct Ledger {K cells=0,quotients=0,candidates=0,hits=0;} work[12];
struct Scan {
    K p,t,e,a,A,T,E,H;
    Residue one,two;
    Ledger& log;
    Scan(K p_,Power head,K t_,Power tail):p(p_),t(t_),e(tail.exp),a(head.exp),
        A(head.code),T(scale(t)),E(scale(e)),H(K(Z(head.mult)*tail.mult)),
        one(H,T*E*10),two(H,T*E*100),log(work[e]){}
    void lift(K Q,K R,K S,K b,K c,K d){
        ++log.cells;
        K B=scale(b),C=scale(c),D=scale(d);
        K U=T*E*D;
        const auto& solve=d<10?one:two;
        Z base=Z(A)*Q*B*R*C*S*U+Z(b)*R*C*S*U+Z(c)*S*U+(d*T+t)*E+e;
        if(base%solve.gcd)return;
        K rem=K(((base/solve.gcd)%solve.mod)*solve.unit%solve.mod);
        K q0=std::max(p+1,Q/10),r0=std::max(p+1,R/10),s0=std::max(p+1,S/10);
        K q1=std::min(Q-1,t-1),r1=std::min(R-1,t-1),s1=std::min(S-1,t-1);
        Z first=(base+Z(U)*(q0*B*R*C*S+r0*C*S+s0)+H-1)/H;
        Z last=(base+Z(U)*(q1*B*R*C*S+r1*C*S+s1))/H;
        Z z=first+(rem+solve.mod-first%solve.mod)%solve.mod;
        for(;z<=last;z+=solve.mod) {
            ++log.quotients;
            Z n=z*H;
            Z chunk=n/(T*E); // remove the final prime/exponent block
            if(chunk%D!=d)throw std::logic_error("terminal digit mismatch");
            chunk/=D;
            K s=K(chunk%S);chunk/=S;
            if(chunk%C!=c)continue;
            chunk/=C;
            K r=K(chunk%R);chunk/=R;
            if(chunk%B!=b)continue;
            chunk/=B;
            K q=K(chunk%Q);chunk/=Q;
            if(chunk!=A || q<Q/10 || r<R/10 || s<S/10 ||
               !(p<q&&q<r&&r<s&&s<t))continue;
            if(!(good[q]&&good[r]&&good[s]))continue;
            ++log.candidates;
            Z product=1;
            for(K i=0;i<b&&product<=z;++i)product*=q;
            for(K i=0;i<c&&product<=z;++i)product*=r;
            for(K i=0;i<d&&product<=z;++i)product*=s;
            if(product==z){
                ++log.hits;
                std::cout<<"hit "<<p<<" "<<a<<" "<<q<<" "<<b<<" "<<r<<" "
                         <<c<<" "<<s<<" "<<d<<" "<<t<<" "<<e<<"\n";
            }
            if((p==2)==(e%2==0) && (p!=5 || e%5==0))
                std::cout<<"lift "<<p<<" "<<a<<" "<<q<<" "<<b<<" "<<r<<" "
                         <<c<<" "<<s<<" "<<d<<" "<<t<<" "<<e<<"\n";
        }
    }
    void run() {
        for(K S=T;S>p;S/=10)for(K R=S;R>p;R/=10)for(K Q=R;Q>p;Q/=10) {
            K q=std::max(Q/10,p+1),r=std::max(R/10,p+1),s=std::max(S/10,p+1);
            if(s>=t)continue;
            Z cap=Z(A+1)*T*E*Q*R*S;
            for(auto b:powers[q]) {
                Z cut=cap*scale(b.exp);
                if(b.mult>(cut*100-1)/(Z(H)*r*s))continue;
                Z hb=Z(H)*b.mult;
                for(auto c:powers[r]) {
                    Z cut2=cut*scale(c.exp);
                    if(c.mult>(cut2*10-1)/(hb*s))continue;
                    Z hc=hb*c.mult;
                    for(auto d:powers[s])
                        if(d.mult<=(cut2*scale(d.exp)-1)/hc)
                            lift(Q,R,S,b.exp,c.exp,d.exp);
                }
            }
        }
    }
};
void run(){
    prepare();
    for(K t:primes)if(t>=11)for(Power v:powers[t]){
        K e=v.exp;
        if(e<3||e>11)continue;
        K lim=1000000*scale(t)*scale(e);
        if(v.mult>=11*lim)continue;
        for(K p:primes){
            if(p>=t)break;
            for(Power h:powers[p]){
                Z den=Z(v.mult)*h.mult;
                if(den>=Z(h.code+1)*lim)continue;
                if(den>=(Z(1)<<63))throw std::logic_error("large outer product");
                Scan(p,h,t,v).run();
            }
        }
    }
    for(int e=3;e<=11;++e){
        const auto& a=work[e];
        std::cout<<"e "<<e<<" cells "<<a.cells<<" quotients "<<a.quotients
                 <<" prime "<<a.candidates<<" hits "<<a.hits<<"\n";
    }
}
}
int main(){audit::run();return !std::cout;}
