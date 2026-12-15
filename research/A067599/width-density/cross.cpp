// Compare projected discrete logs to direct cycles; also expose a narrow
// batch interface for independent checks on older certificates.
#define WIDTH_DENSITY_NO_MAIN
#include "density.cpp"

int main(){
    sieve();build_tests();
    U cases=0;
    for(U m=3;m<=513;m+=2){
        if(m%5==0)continue;
        std::vector<int> log(m,-1);
        U period=0;
        for(U y=1;log[y]<0;y=y*10%m)log[y]=int(period++);
        for(U W=1;W<m;++W)if(std::gcd(m,W)==1){
            U D=0;
            I status=solve(m,W,D);
            insist((status==2)==(log[W]>=0),"small membership");
            if(status==2){
                insist(D==period,"small order");
                U g=std::gcd(D,H);
                insist(projected(m,D,W,g)==(D-U(log[W]))%g,"small projection");
            }
            ++cases;
        }
    }
    std::cout<<"cycles "<<cases<<" "<<tests.size()<<"\n";
    U J,m,flag;
    while(std::cin>>J>>m>>flag){
        U D=0;
        I status=solve(m,m-10*J,D);
        if(status!=2){std::cout<<status<<" 0 0\n";continue;}
        U mass=flag?weigh(J,m,D,std::gcd(H,D)):0;
        std::cout<<status<<" "<<D<<" "<<mass<<"\n";
    }
    return std::cout&&std::cin.eof()?0:1;
}
