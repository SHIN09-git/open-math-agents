// Differential tests only. No test result is an upper bound on r_5(117).
#define FIVE_NO_MAIN
#include "search.cpp"
#include <random>
#include <vector>
#include <set>

using namespace five;
void check(bool b,const char* why) {
    if(!b) throw std::logic_error(why);
}

// Independent enumeration in the original 117 positions.
std::vector<U> residual(int parity,U A) {
    std::vector<U> result;
    for(int d=1;4*d<N;++d)
        for(int i=0;i+4*d<N;++i) {
            U am=0,bm=0;
            for(int x=i;x<=i+4*d;x+=d)
                (((x&1)==parity)?am:bm)|=bit(x/2);
            if(bm && (A&am)==am) result.push_back(bm);
        }
    return result;
}

bool avoids(U a,const std::vector<U>& bad) {
    for(U z:bad) if((z&a)==z) return false;
    return true;
}

void check_capacity() {
    std::vector<unsigned char> ref(1<<W);
    for(U v=0;v<=MASK;++v) {
        bool ok=true;
        for(int i=0;i<W && ok;++i)
            for(int d=1;i+4*d<W;++d) {
                int n=0;
                for(int k=0;k<5;++k) n+=bool(v&bit(i+d*k));
                if(n==5) { ok=false; break; }
            }
        ref[v]=ok?pop(v):0;
    }
    for(int i=0;i<W;++i)
        for(U v=0;v<=MASK;++v) if(v&bit(i))
            ref[v]=std::max(ref[v],ref[v^bit(i)]);
    for(U v=0;v<=MASK;++v) check(capacity[v]==ref[v],"capacity");
}

int main() {
    initialize();
    check_capacity();
    std::mt19937_64 gen(121617);
    int updates=0,solves=0;
    for(int p:{0,1}) {
        Search s(p);
        for(int k=0;k<800;++k) {
            U A=(k==0?full(s.na):gen()&full(s.na));
            s.A=A;
            s.prepare();
            auto bad=residual(p,A);
            std::set<U> got,want;
            for(U z:bad) if(pop(z)<5) want.insert(z);
            for(int d=1;d<=29;d+=2) {
                U h=s.edges[d],t=s.triples[d];
                for(;h;h&=h-1) got.insert((h&-h)*(1+bit(d)));
                for(;t;t&=t-1) got.insert((t&-t)*(1+bit(d)+bit(2*d)));
            }
            check(got==want,"mixed masks");
            U index=0;
            for(int i=0;i<s.nb;++i) {
                check(s.order[i]>=0 && s.order[i]<s.nb,"order range");
                index|=bit(s.order[i]);
            }
            check(index==full(s.nb),"order permutation");

            U R=reverse64(A);
            for(int i=0;i<s.na;++i) {
                U hit=0;
                for(int d=1;3*d<=i && i+d<s.na;++d)
                    if((A&bit(i-d)) && (A&bit(i-2*d)) && (A&bit(i-3*d))) hit|=bit(i+d);
                U actual=(future((R&~bit(63-i))>>(63-i))<<i)&full(s.na);
                check(hit==actual,"A lookahead");
            }
            U v=gen()&full(s.nb);
            for(int i=0;i<s.nb;++i) {
                U old=v&~bit(i), bans=0;
                for(U z:bad) if(z&bit(i)) {
                    U rest=z&~(old|bit(i));
                    if(pop(rest)==1) bans|=rest;
                }
                U actual=s.new_bans(i,old,reverse64(old))&full(s.nb)&~old;
                check(bans==actual,"B update");
                ++updates;
            }

            // Test solver and upper bound on smaller exact subinstances.
            // Internal A violations, if any, are irrelevant to this check.
            U u=0;
            for(int i=0;i<k%12;++i) {
                U b=bit(int(gen()%s.nb));
                if(avoids(u|b,bad)) u|=b;
            }
            U f=0;
            for(int i=0;i<16;++i) {
                U b=bit(int(gen()%s.nb));
                if(!(u&b) && avoids(u|b,bad)) f|=b;
            }
            std::vector<U> masks;
            for(U z:bad) if(!(z&~(u|f))) masks.push_back(z&f);
            int best=0;
            U must=f;
            for(U a=f;;a=(a-1)&f) {
                if(pop(a)>=best && avoids(a,masks)) {
                    if(pop(a)>best) { best=pop(a); must=a; }
                    else must&=a;
                }
                if(!a) break;
            }
            U loose=0;
            int upper=s.bound(f,u,0,loose);
            check(upper>=best && (upper>best || (must&loose)==loose),"packing");
            for(int need=std::max(1,best-1);need<=best+1;++need) {
                bool yes=s.complete(f,u,reverse64(u),need,0);
                check(yes==(need<=best),"B branch result");
                if(yes) check(avoids(s.answer,bad) && pop(s.answer)==pop(u)+need
                    && !(s.answer&~(f|u)) && (s.answer&u)==u,"completion");
                ++solves;
            }
        }
    }
    std::cout<<"capacity entries "<<(1<<W)<<"; mixed instances 1600; "
             <<"B updates "<<updates<<"; B completion cases "<<solves<<"\n";
}
