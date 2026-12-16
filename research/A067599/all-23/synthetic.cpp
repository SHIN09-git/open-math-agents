// Deliberately synthetic prefixes, NOT fixed points. Each is designed
// to force at least one integer match. Check the optimized interval
// solvers against direct enumeration of all possible final fields.
#define WIDE_NO_MAIN
#include "wide.cpp"

int main(){
    T[0]=1;
    for(I i=1;i<=38;++i)T[i]=10*T[i-1];
    for(I i=11;i<100;++i){
        bool prime=true;
        for(I j=2;j*j<=i;++j)if(i%j==0)prime=false;
        if(prime)primes.push_back(i);
    }
    U cases=0,trials=0,integer=0,chosen=0;
    for(I q0:{11u,17u})for(I s0:{19u,31u,91u})for(I b0=1;b0<=3;++b0)
    for(c=1;c<=5;++c) {
        // x.m * P = 10^6 * x.e + tail. P is coprime to 10.
        U mult=1;
        for(I i=0;i<b0;++i)mult*=q0;
        for(I i=0;i<c;++i)mult*=s0;
        I tail=(10*q0+b0)*1000+10*s0+c;
        U m=10000000;
        while((m*(mult%1000000))%1000000!=tail)++m;
        if(m>=11000000)throw std::logic_error("construction");
        Z e=(Z(m)*mult-tail)/1000000;
        if(e>=T[16] || e<1000)throw std::logic_error("synthetic width");
        Prefix x{2,width(U(e)),0,m,e};
        D=x.w+6;limit=T[D]-1;
        // Both final primes have two digits, both exponents have one.
        U counts=0,hits=0;
        for(I q:primes){
            Z v=m;
            for(I b=1;b<=9;++b){
                v*=q;
                Z J=(e*100+q)*10+b;
                Z k=J*1000+c;
                bool low=false,high=false;
                for(I u=q+1;u<=99;++u){
                    Z val=v;
                    for(I i=0;i<c;++i)val*=u;
                    if(val<=k+10*u)low=true;
                    if(val>=k+10*u)high=true;
                    if(val==k+10*u)++hits;
                    ++trials;
                }
                if(c==1)counts+=(v>10*J+10 && v<100*J+10);
                else counts+=(low && high);
            }
        }
        stats[2]=Stats{};
        std::cout<<"synthetic case "<<cases<<"\n";
        if(c==1)linear(x);else repeated(x);
        if(hits==0 || stats[2].hits!=hits || stats[2].tests!=counts)
            throw std::logic_error("different synthetic results");
        integer+=hits;chosen+=counts;++cases;
    }
    std::cout<<"synthetic prefixes "<<cases<<" direct trials "<<trials<<" interval tests "
             <<chosen<<" integer matches "<<integer<<"\n";
}
