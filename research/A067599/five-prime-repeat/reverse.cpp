// Second direction for the nonsingleton middle of A067599 with t^2.
// q is outermost. Lift W=r*V(c)*S+s modulo H/g. Count the common
// ordered prime list, checking products by multiplication and a cap.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
using W=__uint128_t;
using Sgn=__int128_t;
constexpr U MAX=25276251;
std::vector<bool> crossed(MAX/2+2);
bool prime(U z){
    return z==2 || (z>2 && z%2 && !crossed[z/2]);
}
void prepare(){
    for(U p=3;p*p<=MAX;p+=2)
        if(prime(p))
            for(U u=p*p;u<=MAX;u+=2*p)crossed[u/2]=true;
}
U width(U x){
    U r=10;
    while(r<=x)r*=10;
    return r;
}
Sgn ext(Sgn a,Sgn b,Sgn& x,Sgn& y){
    if(b==0){x=1;y=0;return a;}
    Sgn u,v;
    Sgn d=ext(b,a%b,u,v);
    x=v;y=u-v*(a/b);
    return d;
}
struct Residue{
    U g,M,minus;
    Residue(U H,U L):g(std::gcd(H,L)),M(H/g){
        Sgn x,y;
        if(ext(L/g,M,x,y)!=1)throw std::logic_error("nonunit");
        minus=U((M-x)%M);
        if(W(minus)*(L/g)%M!=M-1)throw std::logic_error("inverse");
    }
};
struct Tot{U bins=0,steps=0,candidates=0,sum=0,hits=0;} result[8];
struct Test{
    U q,a,b,t,T,J,H;
    Residue single,pair;
    Test(U p,U e,U f,U u,U v,U head,U h):q(p),a(e),b(f),t(u),T(v),J(head),H(h),
        single(H,100*T),pair(H,1000*T){}
    void lift(U R,U rlo,U rhi,U c,U S,U slo,U shi,U d){
        U C=width(c),D=width(d);
        U scale=T*D*10;
        const auto& z=d<10?single:pair;
        auto& st=result[(b>1)*4+(c>1)*2+(d>1)];
        ++st.bins;
        W zero=W(J)*R*C*S*scale+W(c)*S*scale+(d*T+t)*10+2;
        if(zero%z.g)return;
        U k=U((zero/z.g%z.M)*z.minus%z.M);
        U stride=C*S;
        // Intentionally use the complete block [0,R*C*S).
        for(U x=k;x<R*stride;) {
            ++st.steps;
            U s=x%stride,r=x/stride;
            if(r>=rlo&&r<=rhi&&s>=slo&&s<=shi&&r<s&&r!=5&&s!=5&&prime(r)&&prime(s)){
                W code=zero+W(x)*scale;
                if(code%H)throw std::logic_error("lift");
                std::cout<<"lift "<<a<<" "<<q<<" "<<b<<" "<<r<<" "<<c<<" "<<s<<" "<<d<<" "<<t<<"\n";
                ++st.candidates;
                st.sum+=U(code);
                W outside=code/H,prod=1;
                for(U i=0;i<c&&prod<=outside;++i)prod*=r;
                for(U i=0;i<d&&prod<=outside;++i)prod*=s;
                if(prod==outside){
                    ++st.hits;
                    std::cout<<"hit 2 "<<a<<" "<<q<<" "<<b<<" "<<r<<" "<<c<<" "
                             <<s<<" "<<d<<" "<<t<<" 2"<<std::endl;
                }
            }
            if(R*stride-x<=z.M)break;
            x+=z.M;
        }
    }
    void scan(U Q){
        for(U S=T;S>=Q;S/=10)for(U R=S;R>=Q;R/=10){
            U rlo=std::max(R/10,q+1),rhi=std::min(R-1,t-2);
            U slo=std::max(S/10,rlo+1),shi=std::min(S-1,t-1);
            if(rlo>rhi||slo>shi||(b==1&&rlo>23979))continue;
            W cap=W(J+1)*R*S*T*10;
            // Start with the second middle exponent d; opposite order.
            W u=H;
            for(U d=1;d<=39;++d){
                U D=width(d);
                if(u>(cap*1000-1)/(rlo*slo))break;
                u*=slo;
                if(u*rlo>=cap*D*10)continue;
                W v=u;
                for(U c=1;c<=39;++c){
                    if(v>(cap*D*100-1)/rlo)break;
                    v*=rlo;
                    if((b==1&&c==1&&d==1)||v>=cap*D*width(c))continue;
                    lift(R,rlo,rhi,c,S,slo,shi,d);
                }
            }
        }
    }
};
int main()try{
    prepare();
    U domains=0;
    for(U j=2,T=100;j<=8;++j,T*=10){
        // Partition by exponent a admissible from the last j+2 digits.
        std::array<std::vector<std::uint32_t>,40> buckets;
        for(U t=T/10+1;t<T&&t<=MAX;t+=2)if(prime(t)){
            U v=10*t+2;
            U a=0;while(!(v&1)){v/=2;++a;}
            if(a<j+2)buckets[a].push_back(t);
            else for(U i=j+2;i<=39;++i)buckets[i].push_back(t);
        }
        for(U q=3;q<=23979&&q<T;q+=2)if(q!=5&&prime(q)){
            U Q=width(q);
            for(U a=2;a<=39;++a){
                const auto& list=buckets[a];
                if(list.empty())continue;
                U y=(U(1)<<a),A=2*width(a)+a;
                W ceiling=W(A+1)*10000000*T;
                auto begin=std::upper_bound(list.begin(),list.end(),q+2);
                for(auto it=begin;it!=list.end();++it){
                    U t=*it;
                    W h=W(y)*t*t;
                    if(h*q>=ceiling)break;
                    U head=A*Q+q;
                    for(U b=1;b<=39;++b){
                        h*=q;
                        if(h>=W(head*100+40)*T*100000)break;
                        U J=head*width(b)+b;
                        if(h*(b==1?q+1:1)>=W(J+1)*T*100000)continue;
                        if(h>=W(1)<<63)throw std::logic_error("large H");
                        ++domains;
                        Test(q,a,b,t,T,J,U(h)).scan(Q);
                    }
                }
            }
        }
    }
    std::cout<<"domains "<<domains<<"\n";
    for(int i=1;i<8;++i) {
        const auto& t=result[i];
        std::cout<<"mask "<<i<<" cells "<<t.bins<<" steps "<<t.steps
                 <<" primes "<<t.candidates<<" sum "<<t.sum<<" hits "<<t.hits<<"\n";
    }
    return !std::cout;
}catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
