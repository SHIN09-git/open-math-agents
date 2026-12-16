// Feed real cells or planted offset equations to all eight SIMD lanes.
// Each response is for the supplied q, not a full search.
#define CUBE_TEST
#include "cube.cpp"
#include <sstream>
using namespace cube;
K digits(K x){
    K j=1;
    while(x>=p10[j])++j;
    return j;
}
int main()try{
    sieve(top);
    K kind,t,a,q,r,s;
    while(std::cin>>kind>>t>>a>>q>>r>>s){
        if(t>top||t<11||a<2||a>39||q<=2||q>=t||q==5||
           composite[q]||composite[t])throw std::logic_error("test domain");
        int j=int(digits(t)),i=int(digits(q));
        Digits d(j,int(a));
        Table tab(i,d.m,0);
        K u=inv(d.m,q);
        tab.q.assign(8,J(q));tab.unit.assign(8,J(u));
        tab.low.assign(8,K(P/q));tab.coef.assign(8,K(P*u/q));
        Tail v{};
        Stats stats;
        Plan p{};
        if(kind==0){
            int R=int(r),S=int(s);
            if(!(i<=R&&R<=S&&S<=j))throw std::logic_error("widths");
            if(!d.tail(t,v)){std::cout<<"tail\n";continue;}
            Range bounds;
            bounds.set(v,tab);
            Box box(d,tab,p10[R],p10[S],stats);
            if(box.plan(bounds,1+(i==R)+(i==S),(R==j)+(S==j),p))
                box.scan(p,p.l,p.u);
            if(!stats.pairs){std::cout<<"range\n";continue;}
            if(stats.pairs!=8||stats.hits!=0||stats.direct>1)
                throw std::logic_error("natural hit or instrumentation");
            std::cout<<"natural "<<stats.direct<<" "<<stats.lifts<<" "
                     <<stats.ordered<<" "<<stats.sum<<"\n";
        }else if(kind==1){
            if(a!=2||q>=r||r>=s||s>=t||r==5||s==5||composite[r]||composite[s])
                throw std::logic_error("planted fields");
            Box box(d,tab,p10[digits(r)],p10[digits(s)],stats);
            v.t=t;v.h=t*t;
            Z product=Z(q)*r*s;
            v.B=d.m-K(product%d.m);
            Z l=(product+v.B)/d.m;
            Z terms=Z(q)*box.Y+r*10*box.S+s;
            if(l*v.h<=terms||l>=P)throw std::logic_error("plant invalid");
            p.v=&v;p.X=l*v.h-terms;
            box.setfilter(p,q);
            std::ostringstream suppress;
            auto saved=std::cout.rdbuf(suppress.rdbuf());
            box.scan(p,0,8);
            std::cout.rdbuf(saved);
            if(stats.passed!=8||stats.hits<8)
                throw std::logic_error("planted equation missed");
            std::cout<<"planted\n";
        }else throw std::logic_error("test kind");
    }
    return !std::cout;
}catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
