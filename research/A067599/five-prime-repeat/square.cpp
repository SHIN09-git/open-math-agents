// A067599: t^2 is the last block of five prime powers. At least one
// other odd prime repeats. Lift the quotient z=r^c*s^d, t outermost.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <string>
namespace sq5 {
using K=std::uint64_t;
using Z=__uint128_t;
using I=__int128_t;
constexpr K ceiling=25276251, maxq=23979;
K scale(K v){K x=10;while(x<=v)x*=10;return x;}
K size(K j){return j<10?10:100;}
std::vector<bool> composite(ceiling+1);
std::vector<K> qs;
void sieve(){
    for(K i=2;i<=ceiling;++i)if(!composite[i]){
        if(i>2 && i!=5 && i<=maxq)qs.push_back(i);
        if(i*i<=ceiling)for(K j=i*i;j<=ceiling;j+=i)composite[j]=true;
    }
}
struct Counts {
    K cells=0,lifts=0,fields=0,primes=0,sum=0,hits=0;
    void show(K mask)const {
        std::cout<<"mask "<<mask<<" cells "<<cells<<" lifts "<<lifts
                 <<" fields "<<fields<<" primes "<<primes<<" sum "<<sum
                 <<" hits "<<hits<<std::endl;
    }
};
Counts stats[8];
K tails=0,heads=0,pairs=0,domains=0;
K inverse(Z a,K n) {
    if(n<=1)throw std::logic_error("small modulus");
    K u=n,v=K(a%n);
    I x=0,y=1;
    while(v){
        I z=x-I(u/v)*y;
        K w=u%v;
        x=y;y=z;u=v;v=w;
    }
    if(u!=1)throw std::logic_error("nonunit");
    if(x<0)x+=n;
    if(x<0||x>=n||Z(K(x))*(a%n)%n!=1)throw std::logic_error("inverse");
    return K(x);
}
struct Mod {
    K U,g,m,unit;
    Mod(Z h,K u):U(u),g(std::gcd(K(h%u),u)),m(U/g),unit(inverse(h/g,m)){}
};
struct Fill {
    K a,q,b,t,T,key;
    Z H;
    Mod mod1,mod2;
    Fill(K a_,K q_,K b_,K t_,K T_,K k,Z h)
      :a(a_),q(q_),b(b_),t(t_),T(T_),key(k),H(h),mod1(H,100*T),mod2(H,1000*T){}
    void lift(K R,K S,K c,K d,K C,K D,K r0,K r1,K s0,K s1){
        const auto& mod=d<10?mod1:mod2;
        auto& log=stats[4*(b>1)+2*(c>1)+(d>1)];
        ++log.cells;
        Z n0=(((Z(key)*R*C+c)*S*D+d)*T+t)*10+2;
        if(n0%mod.g)return;
        K rem=K(((n0/mod.g)%mod.m)*mod.unit%mod.m);
        const K step=C*S;
        const Z low=n0+Z(mod.U)*(r0*step+s0);
        const Z high=n0+Z(mod.U)*(r1*step+s1);
        Z z=(low+H-1)/H;
        z+=(rem+mod.m-z%mod.m)%mod.m;
        const Z stop=high/H;
        for(;z<=stop;z+=mod.m) {
            ++log.lifts;
            const Z code=z*H;
            if((code-n0)%mod.U)throw std::logic_error("bad quotient lift");
            K w=K((code-n0)/mod.U),r=w/step,s=w%step;
            if(r<r0||r>r1||s<s0||s>s1||r>=s||r==5||s==5)continue;
            ++log.fields;
            if(composite[r]||composite[s])continue;
            std::cout<<"lift "<<a<<" "<<q<<" "<<b<<" "<<r<<" "<<c<<" "<<s<<" "<<d<<" "<<t<<"\n";
            ++log.primes;
            log.sum+=K(code);
            Z value=z;
            for(K i=0;i<c && value;++i)value=value%r?0:value/r;
            for(K i=0;i<d && value;++i)value=value%s?0:value/s;
            if(value==1) {
                ++log.hits;
                std::cout<<"hit 2 "<<a<<" "<<q<<" "<<b<<" "<<r<<" "<<c
                         <<" "<<s<<" "<<d<<" "<<t<<" 2"<<std::endl;
            }
        }
    }
    void widths(K Q) {
        for(K R=Q;R<=T;R*=10){
            K r0=std::max(q+1,R/10),r1=std::min(R-1,t-2);
            if(r0>r1 || (b==1&&r0>maxq))continue;
            for(K S=R;S<=T;S*=10){
                K s0=std::max(r0+1,S/10),s1=std::min(S-1,t-1);
                if(s0>s1)continue;
                Z cap=Z(key+1)*R*S*T*10;
                Z u=H;
                for(K c=1;c<=39;++c){
                    K C=size(c);
                    if(u>(cap*1000-1)/(r0*s0))break;
                    u*=r0;
                    if(u*s0>=cap*C*10)continue;
                    Z v=u;
                    for(K d=1;d<=39;++d){
                        K D=size(d);
                        if(v>(cap*C*100-1)/s0)break;
                        v*=s0;
                        if((b==1&&c==1&&d==1) || v>=cap*C*D)continue;
                        lift(R,S,c,d,C,D,r0,r1,s0,s1);
                    }
                }
            }
        }
    }
};
void run(K low,K high) {
    sieve();
    for(K t=std::max(low,K(11));t<=high;++t)if(!composite[t]){
        ++tails;
        K T=scale(t);
        int j=__builtin_ctzll(100*T),v=__builtin_ctzll(10*t+2);
        for(K a=2;a<=39;++a) {
            if((v<j && a!=K(v))||(v>=j&&a<K(j)))continue;
            K A=2*size(a)+a;
            Z base=Z(t)*t*(K(1)<<a);
            Z bound=Z(A+1)*10000000*T;
            if(base>=bound)continue;
            ++heads;
            K upper=K((bound-1)/base);
            for(K q:qs){
                if(q>upper||q+2>=t)break;
                ++pairs;
                K Q=scale(q);
                Z H=base;
                K head=A*Q+q;
                for(K b=1;b<=39;++b){
                    K key=head*size(b)+b;
                    H*=q;
                    if(H>=Z(head*100+40)*100000*T)break;
                    Z limit=Z(key+1)*100000*T;
                    if(H>=limit || (b==1&&H*(q+1)>=limit))continue;
                    ++domains;
                    Fill(a,q,b,t,T,key,H).widths(Q);
                }
            }
        }
    }
    std::cout<<"range "<<low<<" "<<high<<" tails "<<tails<<" heads "<<heads
             <<" pairs "<<pairs<<" domains "<<domains<<std::endl;
    for(K m=1;m<8;++m)stats[m].show(m);
    if(!std::cout)throw std::runtime_error("output");
}
} // namespace sq5
int main(int argc,char**argv)try{
    using namespace sq5;
    K lo=11,hi=ceiling;
    if(argc==3){lo=std::stoull(argv[1]);hi=std::stoull(argv[2]);}
    else if(argc!=1)throw std::invalid_argument("usage: square [lower_t upper_t]");
    if(lo<11||hi>ceiling||lo>hi)throw std::invalid_argument("range");
    run(lo,hi);
    return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
