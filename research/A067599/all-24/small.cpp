// OEIS A067599, the one-, two- and three-prime cases at exactly 24 digits.
// For two singleton tail primes the middle width is at most nine here;
// the ten-digit middle case is checked separately by verify_large.py.
// Only the prime(s) preceding the last field use a sieve.
// GCC/Clang with unsigned 128-bit support.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using I=std::uint32_t;
using U=std::uint64_t;
using Z=__uint128_t;
Z T[39],limit;
I D;
std::vector<I> primes;
U one_cases=0,two_ending=0,repeated_pairs=0,repeated_ending=0,single_ending=0,hits=0;
std::string dec(Z n){
    std::string s;
    do{s.push_back(char('0'+n%10));n/=10;}while(n);
    return std::string(s.rbegin(),s.rend());
}
I width(I v){I a=1;while(T[a]<=v)++a;return a;}
Z raised(U v,I e,Z max){
    Z x=1;
    for(I j=0;j<e;++j)if((x*=v)>max)return max+1;
    return x;
}
void found(Z m,Z e,Z r,I c,Z n){
    ++hits;
    std::cout<<"integer "<<dec(m)<<" "<<dec(e)<<" "<<dec(r)<<" "<<c<<" "<<dec(n)<<"\n";
}

// Solve the final field after an exact prefix, by monotone bisection
// if c>=2. r itself is not required to be prime in this check.
void last(Z m,Z e,I w,I prev,I first,U& counter){
    Z cap=limit/m;
    I q=prev+1;
    if(first==1 && m>10 && 10*e<m-10 && m-10<100*e){
        for(I d=width(q);w+d+1<=D;++d){
            if(w+d+1!=D)continue;
            ++counter;
            Z v=e*T[d+1]+1;
            if(v%(m-10))continue;
            Z r=v/(m-10);
            if(r>=q && r>=T[d-1] && r<T[d])found(m,e,r,1,v+10*r);
        }
    }
    // Necessary even without knowing which higher exponent is used.
    if(m*q>=100*(e+1))return;
    for(I c=2;c<=80;++c){
        if(raised(q,c,cap)>cap)break;
        if((m%2)==0 && c%2)continue;
        if((m%2)!=0 && c%2==0)continue;
        I t=width(c);Z B=T[t];
        for(I d=width(q);w+d+t<=D;++d){
            if(w+d+t!=D)continue;
            if(T[d-1]>T[11])break; // r^2 <= limit < 10^24
            U lo=std::max(U(q),U(T[d-1])),hi=U(T[d])-1;
            if(raised(lo,c,cap)>cap)break;
            Z K=e*B*T[d]+c;
            ++counter;
            while(lo<hi){
                U r=lo+(hi-lo)/2;
                Z threshold=(K+B*r-1)/m;
                if(raised(r,c,threshold)>threshold)hi=r;else lo=r+1;
            }
            Z n=K+B*lo;
            if(n%m==0 && raised(lo,c,n/m)==n/m)found(m,e,lo,c,n);
        }
    }
}

void single_pair(Z m,Z e,I w,I p){
    // Both remaining exponents are one. Use every q in every feasible
    // digit interval; do not use the leading equation to tighten it.
    if(m<=100*(e+1)||m>=10000*(e+1)||p==2||p==5)return;
    for(I h=width(p+1);h<=9 && w+2*h+2<=D;++h){
        I lo=std::max(p+1,I(T[h-1])),hi=I(T[h]);
        auto L=std::lower_bound(primes.begin(),primes.end(),lo);
        auto H=std::lower_bound(L,primes.end(),hi);
        Z head=10*e*T[h]+1;
        for(I d=h;w+h+d+2<=D;++d){
            if(w+h+d+2!=D)continue;
            Z c0=head*T[d+1]+1,c1=T[d+2];
            single_ending+=U(H-L);
            for(auto it=L;it!=H;++it){
                I q=*it;
                Z den=m*q-10,k=c0+c1*q;
                if(k%den)continue;
                Z r=k/den;
                if(r>q && r>=T[d-1] && r<T[d])
                    found(m*q,head+Z(10)*q,r,1,k+10*r);
            }
        }
    }
}
int main(int argc,char**argv) try {
    if(argc!=2)throw std::invalid_argument("usage: small D");
    D=I(std::stoul(argv[1]));
    if(D!=24)throw std::invalid_argument("D must be 24");
    T[0]=1;
    for(I j=1;j<=38;++j)T[j]=T[j-1]*10;
    limit=T[D]-1;
    I bound=1000000000;
    {
        std::vector<bool> crossed(bound);
        if(bound==1000000000)primes.reserve(51'000'000);
        for(I i=2;i<bound;++i)if(!crossed[i]){
            primes.push_back(i);
            if(U(i)*i<bound)for(I j=i*i;j<bound;j+=i)crossed[j]=true;
        }
    }
    std::cout<<"digits "<<D<<" sieve "<<bound<<" primes "<<primes.size()<<std::endl;
    for(I i=0;i<primes.size() && primes[i]<=110000;++i){
        I p=primes[i];
        Z m=1;
        for(I a=1;a<=80;++a){
            m*=p;
            if(m>limit)break;
            I w=width(p)+width(a);
            Z e=p*T[width(a)]+a;
            if(p<=80){
                ++one_cases;
                if(w==D && m==e)found(1,0,p,a,m);
            }
            if(m>=10000*(e+1))continue;
            last(m,e,w,p,1,two_ending);
            single_pair(m,e,w,p);
            for(I j=i+1;j<primes.size() && primes[j]<=110000;++j){
                I q=primes[j],h=width(q);
                if(Z(q)*q*q>limit/m || m*q>=10000*(e+1))break;
                // If b>=2 or the final c>=2 the ratio of the
                // two remaining scales to the product is <=10000/q.
                ++repeated_pairs;
                Z M=m;
                for(I b=1;b<=80;++b){
                    M*=q;
                    if(M>limit/(q+1))break;
                    I t=width(b);
                    if(w+2*h+t+1>D)break;
                    Z E=(e*T[h]+q)*T[t]+b;
                    last(M,E,w+h+t,q,b==1?2:1,repeated_ending);
                }
            }
        }
    }
    std::cout<<"one "<<one_cases<<" two "<<two_ending<<" repeated_pairs "
             <<repeated_pairs<<" repeated "<<repeated_ending<<" singles "
             <<single_ending<<" hits "<<hits<<"\n";
    if(!std::cout)throw std::runtime_error("write");
    return 0;
} catch(const std::exception& e){
    std::cerr<<e.what()<<"\n";return 1;
}
