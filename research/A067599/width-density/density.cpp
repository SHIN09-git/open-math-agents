// Four-prime A067599: exact width-class mechanism and an upper density.
// No probabilistic primality or heuristic density is used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using U=std::uint64_t;
using Z=__uint128_t;
using I=std::uint32_t;
using List=std::vector<U>;
void insist(bool v,const char* what){if(!v)throw std::runtime_error(what);}
std::string str(Z n){
    std::string s;
    do{s.push_back(char('0'+n%10));n/=10;}while(n);
    return std::string(s.rbegin(),s.rend());
}

U mul(U a,U b,U n){
    return U(Z(a)*b%n);
}
U power(U a,U b,U n){
    U r=1;
    for(a%=n;b;b>>=1,a=mul(a,a,n))if(b&1)r=mul(r,a,n);
    return r;
}
constexpr I CUT=65536;
I spf[CUT+1];
List primes;
void sieve(){
    for(I n=2;n<=CUT;++n)if(!spf[n]){
        primes.push_back(n);
        for(I j=n;j<=CUT;j+=n)if(!spf[j])spf[j]=n;
    }
}

void factor(U n,List& f);

// For each prime q | n-1 we require an element of order divisible by
// the full q-part of n-1. Then n-1 divides phi(n) and n is prime.
bool certified(U n){
    if(n<=CUT)return n>=2 && spf[n]==n;
    if(power(2,n-1,n)!=1)return false; // reject only
    List f;
    factor(n-1,f);
    std::sort(f.begin(),f.end());
    f.erase(std::unique(f.begin(),f.end()),f.end());
    for(U a=2;a<=2048;++a){
        if(a!=2 && power(a,n-1,n)!=1)return false;
        for(std::size_t i=0;i<f.size();){
            if(power(a,(n-1)/f[i],n)!=1) {
                f[i]=f.back();f.pop_back();
            }else ++i;
        }
        if(f.empty())return true;
    }
    throw std::runtime_error("unresolved primality");
}

// A divisor proposal only. Every successful split is checked in factor.
U split(U n){
    for(U c=1;c<=100;++c){
        U x=2,y=2;
        auto step=[&](U t){U r=mul(t,t,n)+c;return r<n?r:r-n;};
        for(I span=1;span<=(1u<<18);span*=2){
            x=y;
            for(I i=0;i<span;++i)y=step(y);
            for(I k=0;k<span;k+=64){
                U v=1,t=y;
                for(I i=k;i<std::min(k+64,span);++i){
                    y=step(y);
                    v=mul(v,x>y?x-y:y-x,n);
                }
                U g=std::gcd(v,n);
                if(g>1){
                    if(g!=n)return g;
                    for(I i=k;i<std::min(k+64,span);++i){
                        t=step(t);g=std::gcd(x>t?x-t:t-x,n);
                        if(g>1&&g<n)return g;
                    }
                    goto restart;
                }
            }
        }
        restart:;
    }
    throw std::runtime_error("unsplit composite");
}
void factor(U n,List& out){
    if(n>CUT)for(U p:primes){
        if(p>97)break;
        while(n%p==0){out.push_back(p);n/=p;}
    }
    if(n<=CUT){
        while(n>1){out.push_back(spf[n]);n/=spf[n];}
        return;
    }
    if(certified(n)){out.push_back(n);return;}
    U q=split(n);
    insist(q>1 && q<n && n%q==0,"bad divisor");
    factor(q,out);factor(n/q,out);
}
struct Local{U mod,order;};
U ord(U u,U p){
    U d=u-u/p;
    List f;
    factor(d,f);
    insist(power(10,d,u)==1,"group exponent");
    for(U q:f)if(d%q==0 && power(10,d/q,u)==1)d/=q;
    return d;
}

// Find e modulo w | order with (10^e * W)^(order/w) = 1 mod u.
// At calls, prior local tests establish that such e exists.
U projected(U u,U order,U W,U w){
    if(w==1)return 0;
    insist(w<=U(1)<<28 && order%w==0,"projection span");
    U h=order/w,b=power(10,h,u),v=power(W,h,u);
    if(w<=64){
        for(U j=0;j<w;++j,v=mul(v,b,u))if(v==1)return j;
    }else{
        U step=1;while(step*step<w)++step;
        std::unordered_map<U,U> tab;
        tab.reserve(2*step);
        U t=1;
        for(U j=0;j<step;++j){
            tab[t]=j;t=mul(t,b,u);
        }
        // v * b^(k*step) = b^j implies e = k*step-j mod w.
        for(U k=1;k*step<w+step;++k){
            v=mul(v,t,u);
            auto it=tab.find(v);
            if(it!=tab.end())return (k*step-it->second)%w;
        }
    }
    throw std::runtime_error("projected logarithm not found");
}

// Status 0: a local obstruction; 1: pairwise incompatibility;
// 2: one width class exists, with exact period D.
I solve(U m,U W,U& D){
    List f;
    factor(m,f);
    std::sort(f.begin(),f.end());
    D=1;
    std::array<Local,20> parts{};
    std::size_t count=0;
    for(std::size_t i=0;i<f.size();){
        U p=f[i],u=1;
        while(i<f.size()&&f[i]==p){u*=p;++i;}
        U d=ord(u,p);
        if(power(W,d,u)!=1)return 0;
        insist(count<parts.size(),"components");
        parts[count++]={u,d};
        D=D/std::gcd(D,d)*d;
        insist(D<=m,"period");
    }
    for(std::size_t i=0;i<count;++i)for(std::size_t j=0;j<i;++j){
        auto a=parts[i],b=parts[j];
        U h=std::gcd(a.order,b.order);
        if(h>1 && projected(a.mod,a.order,W,h)!=projected(b.mod,b.order,W,h))
            return 1;
    }
    return 2;
}
// Base residues, and at most one additional prime digit per test.
constexpr U H=720,SMALL=65536;
constexpr Z UNIT=Z(1000000000000ULL)*1000000000000ULL;
constexpr U PROB=1000000000000ULL;
struct Test {
    U p,h,w,t,digit_scale;
    std::vector<std::uint16_t> exponent;
};
std::vector<Test> tests;
void build_tests(){
    for(U p:primes){
        if(p>SMALL)break;
        if(p==2 || p==5)continue;
        U h=ord(p,p),w=std::gcd(h,H),t=h/w;
        if(t!=1 && spf[t]!=t)continue;
        U s=1;
        if(t>1)while((h/t)% (s*t)==0)s*=t;
        Test test{p,h,w,t,s,std::vector<std::uint16_t>(p,65535)};
        U y=1;
        for(U j=0;j<h;++j){
            test.exponent[y]=std::uint16_t((h-j)%h);
            y=y*10%p;
        }
        tests.push_back(std::move(test));
    }
    std::sort(tests.begin(),tests.end(),[](const Test& a,const Test& b){
        return a.t<b.t || (a.t==b.t && a.p<b.p);
    });
}
U inverse(U a,U m){
    if(m==1)return 0;
    std::int64_t r=std::int64_t(m),s=std::int64_t(a),x=0,y=1;
    while(s){
        auto q=r/s;
        r-=q*s;std::swap(r,s);
        x-=q*y;std::swap(x,y);
    }
    insist(r==1,"inverse");
    return U((x%std::int64_t(m)+std::int64_t(m))%std::int64_t(m));
}
struct Slot{U digit,offset,step;};
constexpr U MAXROWS=7000;
std::array<Slot,MAXROWS> slots;
std::array<U,H> live,marked,counts,touched;
U weigh(U J,U m,U D,U g){
    const U l=H/g;
    const U e=projected(m,D,m-10*J,g);
    std::fill_n(live.begin(),l,PROB);
    std::fill_n(marked.begin(),l,0);
    std::fill_n(counts.begin(),l,0);
    U epoch=0;
    for(std::size_t a=0,b;a<tests.size();a=b){
        U t=tests[a].t,scale=tests[a].digit_scale;
        bool fixed=(D/g)%t==0;
        U known=~U(0),n=0;
        for(b=a;b<tests.size() && tests[b].t==t;++b){
            const auto& row=tests[b];
            U target=row.exponent[(row.p-10*J%row.p)%row.p];
            if(target==65535 || m%row.p==0)continue;
            U delta=(target+row.w-e%row.w)%row.w;
            U v=std::gcd(row.w,g);
            if(delta%v)continue;
            U step=row.w/v;
            U offset=(delta/v*inverse(g/v,step))%step;
            insist(l%step==0 && (e+g*offset)%row.w==target%row.w &&
                   row.digit_scale==scale,"projected sieve");
            U digit=target/scale%t;
            if(fixed){
                if(known==~U(0)){
                    insist(D%(t*scale)==0,"available fixed digit");
                    known=projected(m,D,m-10*J,t*scale)/scale%t;
                }
                if(digit!=known)continue;
                if(step==1)return 0;
                for(U j=offset;j<l;j+=step)live[j]=0;
            }else{
                insist(n<MAXROWS,"slots");
                slots[n++]={digit,offset,step};
            }
        }
        if(!n)continue;
        std::sort(slots.begin(),slots.begin()+n,[](const Slot& x,const Slot& y){
            return x.digit<y.digit;
        });
        U touched_count=0;
        for(U i=0;i<n;++i){
            const Slot& slot=slots[i];
            if(!i||slot.digit!=slots[i-1].digit)++epoch;
            for(U j=slot.offset;j<l;j+=slot.step)if(live[j]&&marked[j]!=epoch){
                marked[j]=epoch;
                if(!counts[j]++)touched[touched_count++]=j;
            }
        }
        for(U i=0;i<touched_count;++i){
            U j=touched[i],k=counts[j];
            insist(k<=t,"forbidden digits");
            live[j]=(live[j]*(t-k)+t-1)/t;
            counts[j]=0;
        }
    }
    U total=0;
    for(U i=0;i<l;++i)total+=live[i];
    return total;
}
struct Stats{
    U width=0,clean=0,local=0,inconsistent=0,possible=0,kept=0;
    Z before=0,after=0;
};
Stats data[8];
U scale(U p){
    U s=10;while(s<=p)s*=10;return s;
}
struct Field {U p,exponent,power,block,size;};
std::vector<std::vector<Field>> fields;
void make_fields(){
    for(U p:primes){
        if(p>3265)break;
        if(p==2||p==5)continue;
        std::vector<Field> v;
        for(U i=1,x=p;i<=32&&x<1000000000000ULL;x*=p,++i){
            U s=scale(p)*scale(i);
            if(x<1000000*s)v.push_back({p,i,x,p*scale(i)+i,s});
        }
        fields.push_back(v);
    }
}

void enumerate(U part,U parts){
    U counter=0;
    for(const auto& R:fields){
        U r=R[0].p;
        if(r<11)continue;
        for(U c=3,z=r*r*r;c<=7 && 3*(z/r)<32000000;++c,z*=r){
            U S=scale(r)*10,tail=10*r+c;
            auto& d=data[c];
            for(const auto& Q:fields){
                if(Q[0].p>=r)break;
                for(auto b:Q){
                    if(b.exponent>20)continue;
                    if(Z(3)*z*b.power>=Z(3200)*b.size*S)continue;
                    for(const auto& P:fields){
                        if(P[0].p>=b.p)break;
                        for(auto a:P){
                            U J=(a.block*b.size+b.block)*S+tail;
                            Z value=Z(a.power)*b.power*z-10;
                            if(value<=10*J||value>=Z(100)*J)continue;
                            insist(value<(Z(1)<<56),"modulus bound");
                            if(counter++%parts!=part)continue;
                            ++d.width;
                            U m=U(value);
                            if(std::gcd(m,10*J)!=1)continue;
                            ++d.clean;
                            U D=0;
                            I status=solve(m,m-10*J,D);
                            if(status==0){++d.local;continue;}
                            if(status==1){++d.inconsistent;continue;}
                            ++d.possible;
                            U g=std::gcd(H,D);
                            U survivors=weigh(J,m,D,g);
                            if(survivors)++d.kept;

                            d.before+=(UNIT+D-1)/D;
                            Z den=Z(H/g)*D;
                            d.after+=((UNIT/PROB)*survivors+den-1)/den;
                        }
                    }
                }
            }
        }
    }
}

#ifndef WIDTH_DENSITY_NO_MAIN
int main(int argc,char**argv)try{
    if(argc!=3)throw std::invalid_argument("usage: density index parts");
    U part=std::stoull(argv[1]),parts=std::stoull(argv[2]);
    if(part>=parts || parts>65536)throw std::invalid_argument("part");
    sieve();build_tests();make_fields();enumerate(part,parts);
    std::cout<<"part "<<part<<" of "<<parts<<" test primes "<<tests.size()<<"\n";
    for(I c=3;c<=7;++c){
        const auto& d=data[c];
        std::cout<<c<<" "<<d.width<<" "<<d.clean<<" "<<d.local<<" "<<d.inconsistent
                 <<" "<<d.possible<<" "<<d.kept
                 <<" "<<str(d.before)<<" "<<str(d.after)<<"\n";
    }
    if(!std::cout)throw std::runtime_error("output");
    return 0;
}catch(const std::exception& e){
    std::cerr<<e.what()<<"\n";return 1;
}
#endif
