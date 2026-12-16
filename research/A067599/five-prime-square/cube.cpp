// A067599, five primes, terminal t^2, three singleton middle primes.
// Exact one-sided fixed-point residue sieve. Every putative hit is
// decoded and checked as an exact integer; no floating-point filters.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__AVX512DQ__) && !defined(NO_SIMD)
#include <immintrin.h>
#define DISPATCH512 1
#endif
namespace cube {
using K=std::uint64_t;
using J=std::uint32_t;
using Z=__uint128_t;
using I=__int128_t;
constexpr K top=239791576, D=1000000000, width=32768, batch=1024;
constexpr Z P=Z(1)<<64;
constexpr K p10[10]={1,10,100,1000,10000,100000,1000000,10000000,100000000,1000000000};
struct Stats {
    K tails=0,boxes=0,pairs=0,coarse=0,direct=0,passed=0,lifts=0,ordered=0,sum=0,hits=0;
    void out(int j,int a,int q)const{
        std::cout<<"j "<<j<<" a "<<a<<" q "<<q<<" tails "<<tails<<" boxes "<<boxes
          <<" pairs "<<pairs<<" coarse "<<coarse<<" direct "<<direct
          <<" passed "<<passed<<" lifts "<<lifts<<" ordered "<<ordered
          <<" sum "<<sum<<" hits "<<hits<<std::endl;
    }
};
std::vector<bool> composite;
std::vector<J> primes;
void sieve(K high) {
    composite.assign(high+1,false);composite[0]=true;composite[1]=true;
    for(K i=2;i<=high;++i)if(!composite[i]){
        if(i!=2 && i!=5)primes.push_back(J(i));
        if(i*i<=high)for(K k=i*i;k<=high;k+=i)composite[k]=true;
    }
}
K inv(K a,K n) {
    K u=n,v=a%n;
    I x=0,y=1;
    while(v){
        I z=x-I(u/v)*y;
        K w=u%v;
        x=y;y=z;u=v;v=w;
    }
    if(x<0)x+=n;
    if(u!=1||x<0||x>=n||Z(K(x))*a%n!=1)throw std::logic_error("inverse");
    return K(x);
}
Z power(K v,int k){
    return (k==1?Z(v):k==2?Z(v)*v:Z(v)*v*v);
}
K ceiling_root(K v,int k){
    // v/D >=1, <=1000. The seed has no bearing on the bound.
    if(v>=K(power(10,k))*D)return 10*D;
    if(k==1)return v;
    Z goal=Z(v)*power(D,k-1);
    K guess=K(k==2?std::sqrt(double(goal)):std::cbrt(double(goal)));
    while(power(guess,k)<goal)++guess;
    while(guess && power(guess-1,k)>=goal)--guess;
    return guess;
}
struct Tail {
    K t,h,B,x0;
    K qlow[3],qhigh[3];
};
struct Digits{
    int j,a;
    K T,A,g,U,m;
    Digits(int j_,int a_):j(j_),a(a_),T(p10[j]),A((a<10?20:200)+a),
      g(K(1)<<std::min(a,j+2)),U(100*T),m(U/g){}
    bool tail(K t,Tail& v)const{
        K suffix=10*T+10*t+2;
        if(suffix%g || (a<j+2 && !(suffix/g%2)))return false;
        Z H=(Z(1)<<a)*t*t;
        if(H<=A*10000*T || H>=Z(A+1)*10000000*T)return false;
        K h=K(H/g);
        K B=m-K(Z(suffix/g)*inv(h,m)%m);
        Z num=suffix/g+Z(h)*B;
        if(num%m)throw std::logic_error("constant residue");
        v.t=t;v.h=h;v.B=B;v.x0=K(num/m);
        K L=K(Z(A)*10000000*T*D/H);
        K V=K((Z(A+1)*10000000*T*D+H-1)/H);
        for(int k=0;k<3;++k){
            Z factor=(k==0?Z(1):power(T,k)), den=(k==0?Z(1):power(t,k));
            v.qlow[k]=std::min(K(10*D),K(Z(L)*factor/(100*den)));
            v.qhigh[k]=ceiling_root(V,k+1);
        }
        return true;
    }
};
struct Table {
    K Q,m;
    std::vector<J> q,unit;
    std::vector<K> low,coef;
    Table(int i,K m_,K qcap):Q(p10[i]),m(m_){
        auto start=std::lower_bound(primes.begin(),primes.end(),Q/10);
        auto stop=std::upper_bound(primes.begin(),primes.end(),std::min(qcap,Q-1));
        if(stop<=start)return;
        q.assign(start,stop);
        low.resize(q.size());coef.resize(q.size());unit.resize(q.size());
        for(K l=0;l<q.size();++l){
            K x=q[l],u=inv(m,x);
            unit[l]=J(u);low[l]=K(P/x);coef[l]=K(P*u/x);
        }
    }
};
struct Range {
    const Tail *v;
    J begin[3],end[3];
    void set(const Tail& tt,const Table& tab){
        v=&tt;
        for(int k=0;k<3;++k){
            K lo=(tab.Q/10)*tt.qlow[k]/D;
            K hi=std::min(tt.t-3,(tab.Q/10)*tt.qhigh[k]/D);
            begin[k]=J(std::lower_bound(tab.q.begin(),tab.q.end(),lo)-tab.q.begin());
            end[k]=J(std::upper_bound(tab.q.begin(),tab.q.end(),hi)-tab.q.begin());
        }
    }
};
struct Plan {
    const Tail* v;
    Z X;
    K x,bias,guard;
    J l,u;
};
struct Box {
    const Digits& dig;
    const Table& tab;
    K R,S;
    Z Y;
    Stats& stats;
    Box(const Digits& e,const Table& f,K r,K s,Stats& log):
        dig(e),tab(f),R(r),S(s),Y(Z(100)*R*S),stats(log){}
    void decode(const Tail& v,K q,K l,Z w) {
        ++stats.lifts;
        K r=K(w/(10*S)),s=K(w%(10*S));
        if(r<R/10||r>=R||s<S/10||s>=S||!(q<r&&r<s&&s<v.t)||
           !(r%2&&s%2)||r==5||s==5)return;
        ++stats.ordered;
        stats.sum+=K(Z(q)*r*s)+v.t;
        if(Z(q)*r*s==Z(dig.m)*l-v.B&&!composite[r]&&!composite[s]) {
            ++stats.hits;
            std::cout<<"hit 2 "<<dig.a<<" "<<q<<" 1 "<<r<<" 1 "<<s<<" 1 "
                     <<v.t<<" 2"<<std::endl;
        }
    }
    void exact(const Plan& p,K i){
        ++stats.passed;
        const auto& v=*p.v;
        K q=tab.q[i];
        Z start=p.X+q*Y;
        K low=K((start+v.h-1)/v.h);
        K residue=(v.B*tab.unit[i])%q;
        K l=low+(q+residue-low%q)%q;
        Z z=Z(l)*v.h;
        for(;z<start+Y;l+=q,z+=Z(v.h)*q)decode(v,q,l,z-start);
    }
    void broad(const Plan& p,K first,K last){
        const auto& v=*p.v;
        for(K l=first;l<=last;++l) {
            ++stats.direct;
            Z total=Z(v.h)*l-p.X;
            K q=K(total/Y);
            if(q==2||q==5||composite[q]||(Z(dig.m)*l-v.B)%q)continue;
            decode(v,q,l,total-q*Y);
        }
    }
    bool plan(const Range& r,int ties,int topcount,Plan& p) {
        J i=r.begin[topcount],j=r.end[ties-1];
        if(i>=j)return false;
        const Tail& v=*r.v;
        ++stats.boxes;stats.pairs+=j-i;
        p.v=&v;p.l=i;p.u=j;
        p.X=(Z(dig.A)*tab.Q*10+1)*10*R*S+S+v.x0;
        const K lo=tab.q[i],hi=tab.q[j-1];
        if(Y<v.h) {
            K first=K((p.X+lo*Y+v.h-1)/v.h);
            K last=K((p.X+(hi+1)*Y-1)/v.h);
            if(first>last)return false;
            if(last-first<1+(j-i)/48){broad(p,first,last);return false;}
        }
        stats.coarse+=j-i;
        setfilter(p,lo);
        return true;
    }
    void setfilter(Plan& p,K lo)const {
        const Tail& v=*p.v;
        p.x=K(p.X/v.h);
        const K k=K((Y%v.h)*P/v.h);
        p.bias=v.B-k;
        const Z limit=(Y/v.h+2)*(P/lo+1)+p.x+1+v.B;
        p.guard=limit>=P?~K(0):K(limit);
    }
    void scan(const Plan& p,J l,J u) {
#ifdef DISPATCH512
        const auto x=_mm512_set1_epi64(p.x),B=_mm512_set1_epi64(p.v->B);
        const auto c=_mm512_set1_epi64(p.bias),D0=_mm512_set1_epi64(p.guard);
        for(;l+8<=u;l+=8) {
            auto f=_mm512_loadu_si512(tab.low.data()+l);
            auto g=_mm512_loadu_si512(tab.coef.data()+l);
            auto diff=_mm512_sub_epi64(_mm512_mullo_epi64(g,B),_mm512_mullo_epi64(f,x));
            unsigned selected=_mm512_cmple_epu64_mask(_mm512_add_epi64(c,diff),D0);
            while(selected){
                exact(p,l+__builtin_ctz(selected));
                selected&=selected-1;
            }
        }
#endif
        for(;l<u;++l)
            if(p.bias+p.v->B*tab.coef[l]-p.x*tab.low[l]<=p.guard)exact(p,l);
    }
    void process(const Range* bounds,K n,int ties,int topcount){
        std::array<Plan,batch> plans;
        K count=0,low=tab.q.size(),high=0;
        for(K k=0;k<n;++k){
            auto& p=plans[count];
            if(!plan(bounds[k],ties,topcount,p))continue;
            low=std::min(low,K(p.l));high=std::max(high,K(p.u));++count;
        }
        for(K offset=low;offset<high;offset+=width)
            for(K k=0;k<count;++k){
                const auto& p=plans[k];
                J l=J(std::max(offset,K(p.l))),u=J(std::min(offset+width,K(p.u)));
                if(l<u)scan(p,l,u);
            }
    }
};
void group(int j,int a,K lo,K hi,int first,int last){
    Digits d(j,a);
    std::vector<Tail> tails;
    for(auto it=std::lower_bound(primes.begin(),primes.end(),std::max(lo,p10[j-1]));
        it!=primes.end()&&*it<=hi&&*it<d.T;++it){
        Tail v;
        if(d.tail(*it,v))tails.push_back(v);
    }
    if(tails.empty())return;
    for(int i=first;i<=std::min(j,last);++i){
        Stats stats;stats.tails=tails.size();
        Table tab(i,d.m,tails.back().t-3);
        for(K p=0;p<tails.size();p+=batch){
            K n=std::min(batch,tails.size()-p);
            std::array<Range,batch> bounds;
            for(K k=0;k<n;++k)bounds[k].set(tails[p+k],tab);
            for(int r=i;r<=j;++r)for(int s=r;s<=j;++s)
                Box(d,tab,p10[r],p10[s],stats).process(bounds.data(),n,
                    1+(r==i)+(s==i),(r==j)+(s==j));
        }
        stats.out(j,a,i);
    }
}
void run(K t0,K t1,int alo,int ahi,int qlo,int qhi){
    sieve(t1);
    for(int j=2;j<=9;++j){
        K low=std::max(t0,p10[j-1]),high=std::min(t1,p10[j]-1);
        if(low>high)continue;
        for(int a=alo;a<=ahi;++a)
            if((Z(1)<<a)*low*low<Z((a<10?20:200)+a+1)*10000000*p10[j])
                group(j,a,low,high,qlo,qhi);
    }
    if(!std::cout)throw std::runtime_error("output");
}
}
#ifndef CUBE_TEST
int main(int argc,char**argv)try{
    using namespace cube;
    K lo=11,hi=top;
    int first=2,last=39,ql=1,qh=9;
    if(argc==7){
        lo=std::stoull(argv[1]);hi=std::stoull(argv[2]);
        first=std::stoi(argv[3]);last=std::stoi(argv[4]);
        ql=std::stoi(argv[5]);qh=std::stoi(argv[6]);
    }else if(argc!=1)throw std::invalid_argument("usage: cube [t_low t_high a_min a_max q_width_min q_width_max]");
    if(lo<11||lo>hi||hi>top||first<2||first>last||last>39||
       ql<1||ql>qh||qh>9)throw std::invalid_argument("invalid range");
    run(lo,hi,first,last,ql,qh);
    return 0;
}catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
#endif
