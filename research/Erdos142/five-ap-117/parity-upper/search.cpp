// Standalone search: is there a 69-point 5-AP-free subset of {0,...,116}?
// No external bounds, witness files, solvers, or symmetry assumptions on the set.
// g++ -O3 -std=c++17 -march=native search.cpp -o search
// ./search 0      # one of the 1024 disjoint work units
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#ifdef __BMI2__
#include <immintrin.h>
#endif

namespace five {
using U = std::uint64_t;
constexpr int N = 117, K = 69, MIN_A = (K+1)/2;
constexpr int H = 18, GROUPS = 1024, BLOCK = (1<<H)/GROUPS;
constexpr int W = 19;
constexpr U MASK = (U(1)<<W)-1;
constexpr U S2 = 0x5555555555555555ULL, S3 = 0x9249249249249249ULL;
constexpr U S4 = 0x1111111111111111ULL;

inline int pop(U m) { return __builtin_popcountll(m); }
inline int low(U m) { return __builtin_ctzll(m); } // called only for nonzero m
inline U bit(int i) { return U(1)<<i; }
inline U full(int n) { return bit(n)-1; }

inline U extract(U a,U mask) {
#ifdef __BMI2__
    return _pext_u64(a,mask);
#else
    U out=0, v=1;
    for(;mask;mask&=mask-1,v<<=1) if(a&(mask&-mask)) out|=v;
    return out;
#endif
}
inline U deposit(U a,U mask) {
#ifdef __BMI2__
    return _pdep_u64(a,mask);
#else
    U out=0;
    for(;mask;mask&=mask-1,a>>=1) if(a&1) out|=mask&-mask;
    return out;
#endif
}
inline U reverse64(U x) {
    x=((x>>1)&S2)|((x&S2)<<1);
    x=((x>>2)&0x3333333333333333ULL)|((x&0x3333333333333333ULL)<<2);
    x=((x>>4)&0x0f0f0f0f0f0f0f0fULL)|((x&0x0f0f0f0f0f0f0f0fULL)<<4);
    return __builtin_bswap64(x);
}

// Maximum 5-AP-free submask size for every W-bit support.
std::uint8_t capacity[1<<W];
void initialize() {
    for(U m=0;m<=MASK;++m) {
        int best=pop(m);
        for(int d=1;4*d<W;++d) {
            U q=m&(m>>d)&(m>>(2*d))&(m>>(3*d))&(m>>(4*d));
            if(!q) continue;
            U z=q&-q;
            best=0;
            for(int k=0;k<5;++k)
                best=std::max(best,int(capacity[m^(z<<(k*d))]));
            break;
        }
        capacity[m]=std::uint8_t(best);
    }
}
inline bool enough(U f,int need) {
    int n=pop(f);
    if(n<need) return false;
    if(n>=need+11) return true; // skip a bound, never a branch
    U h=f>>low(f); // in all calls need>=1
    return capacity[h&MASK]+capacity[(h>>W)&MASK]+
        capacity[(h>>(2*W))&MASK]+pop(h>>(3*W))>=need;
}

// In increasing order on A, adding i bans i+d if i-d,i-2d,i-3d
// are already selected. Bit d of left records i-d.
inline U future(U left) {
    return left & extract(left,S2) & extract(left,S3);
}

// B is unordered. Given a new i, return positive displacements
// to a fifth forbidden point from internal APs of B alone.
// a_j[d] = selected at i+jd, b_j[d] = selected at i-jd.
inline U internal(U a,U a2,U a3,U a4,U b,U b2,U b3) {
    U h=(a2&a3&a4)|(b&a2&a3)|(b2&b&a2)|(b3&b2&b);
    h|=deposit(a&((a3&a4)|(b&a3)|(b2&b)),S2);
    h|=deposit(a&a2&(a4|b),S3);
    h|=deposit(a&a2&a3,S4);
    return h;
}

// Mixed APs leave either a forbidden pair or a forbidden triple on B.
struct Search {
    int p, na, nb;
    U a_nodes=0,b_nodes=0,total=0,checked=0,prefixes=0,fingerprint=0;
    U aw[60]{};
    U A=0,answer=0;
    U adj[60],center[60],forward[60],backward[60],edges[30],triples[30];
    int order[60];

    explicit Search(int parity) : p(parity),na(59-p),nb(58+p) {}

    void prepare() {
        std::fill_n(adj,60,0); std::fill_n(center,60,0);
        std::fill_n(forward,60,0); std::fill_n(backward,60,0);
        for(int d=1;d<=29;d+=2) {
            U pair=A&(A>>d);
            U f=edges[d]=(pair&(A>>(2*d)))<<((d-1)/2+p);
            while(f) {
                int i=low(f); f&=f-1;
                adj[i]|=bit(i+d); adj[i+d]|=bit(i);
            }
            U t=triples[d]=(pair>>((d+1)/2-p))&full(nb-2*d);
            while(t) {
                int i=low(t); t&=t-1;
                forward[i]|=bit(d);
                center[i+d]|=bit(d);
                backward[i+2*d]|=bit(d);
            }
        }
        // Heuristic order only. At most 30 pair neighbors, 45 triples.
        int bucket[128]={}, score[60]={};
        for(int i=0;i<nb;++i) {
            score[i]=2*pop(adj[i])+(pop(center[i])+pop(forward[i])+pop(backward[i]))/4;
            ++bucket[score[i]];
        }
        for(int i=126;i>=0;--i) bucket[i]+=bucket[i+1];
        for(int i=0;i<nb;++i) order[--bucket[score[i]]]=i;
    }

    inline U new_bans(int i,U u,U rev) const {
        U a=u>>i, b=rev>>(63-i);
        U a2=extract(a,S2),b2=extract(b,S2);
        U a3=extract(a,S3),b3=extract(b,S3);
        U a4=extract(a,S4),b4=extract(b,S4);
        U R=internal(a,a2,a3,a4,b,b2,b3);
        U L=internal(b,b2,b3,b4,a,a2,a3);
        R|=(center[i]&b)|deposit(forward[i]&a,S2)|(forward[i]&a2);
        L|=(center[i]&a)|deposit(backward[i]&b,S2)|(backward[i]&b2);
        return adj[i]|(R<<i)|reverse64(L<<(63-i));
    }

    static inline U pack_edges(U f,U starts,int d) {
        U q=starts&f&(f>>d);
        U h=q&~(q<<d);
        return f&~(h|(h<<d));
    }
    inline U pack_pairs(U f,U u) const {
        for(int d=1;d<=29;d+=2) {
            U t=triples[d];
            U extra=(t&(u>>(2*d)))|((t&u)<<d);
            f=pack_edges(f,edges[d]|extra,d);
            f=pack_edges(f,t&(u>>d),2*d);
        }
        return f;
    }
    inline U pack_triples(U f) const {
        for(int d=1;d<=29;d+=2) {
            U q=triples[d]&f&(f>>d)&(f>>(2*d));
            U h=q&~(q<<d)&~(q<<(2*d));
            f&=~(h|(h<<d)|(h<<(2*d)));
        }
        return f;
    }
    // Return an upper bound on additional choices. If tight,
    // every point in 'loose' must be taken.
    inline int bound(U f,U u,int need,U& loose) const {
        U m=pack_pairs(f,u);
        int upper=(pop(f)+pop(m))/2;
        if(upper<need) return upper;
        U t=(pop(m)>=3)?pack_triples(m):m;
        upper-=(pop(m)-pop(t))/3;
        if(upper<need) return upper;
        if(pop(t)>=5) {
            for(int d=1;d<=14;++d) {
                U q=t&(t>>d)&(t>>(2*d))&(t>>(3*d))&(t>>(4*d));
                while(q) {
                    U z=q&-q;
                    t&=~(z|(z<<d)|(z<<(2*d))|(z<<(3*d))|(z<<(4*d)));
                    if(--upper<need) return upper;
                    q=t&(t>>d)&(t>>(2*d))&(t>>(3*d))&(t>>(4*d));
                }
            }
        }
        loose=t;
        return upper;
    }

    bool complete(U f,U u,U rev,int need,int idx) {
        while(pop(f)>=need) {
            ++b_nodes;
            if(need==1) { answer=u|(f&-f); return true; }
            if(pop(f)-need<=27) {
                U loose=0;
                int upper=bound(f,u,need,loose);
                if(upper<need) return false;
                if(upper==need && loose) {
                    int i=low(loose);
                    U bad=new_bans(i,u,rev);
                    if(bad&loose) return false;
                    return complete((f^bit(i))&~bad,u|bit(i),rev|bit(63-i),need-1,idx);
                }
            }
            if(!enough(f,need)) return false;
            while(!(f&bit(order[idx]))) ++idx;
            int i=order[idx++];
            f^=bit(i);
            if(complete(f&~new_bans(i,u,rev),u|bit(i),rev|bit(63-i),need-1,idx))
                return true;
            // f now represents the branch excluding i.
        }
        return false;
    }

    void test(U u,U rev,int size) {
        ++total; ++aw[size];
        if((rev>>(64-na))>u) return;
        ++checked;
        fingerprint+=u; // checksum mod 2^64 only
        A=u;
        prepare();
        if(complete(full(nb),0,0,K-size,0)) {
            std::cerr<<"possible witness, parity and two masks: "<<p<<" "<<A<<" "<<answer<<"\n";
            std::exit(2);
        }
    }

    void extend(U f,U u,U rev,int size) {
        while(f && (size>=MIN_A || enough(f,MIN_A-size))) {
            ++a_nodes;
            int i=low(f);
            f&=f-1;
            U left=f&~(future(rev>>(63-i))<<i);
            U u1=u|bit(i),r1=rev|bit(63-i);
            if(size+1>=MIN_A) test(u1,r1,size+1);
            extend(left,u1,r1,size+1);
        }
    }

    void prefix(U m) {
        U u=0,rev=0,f=full(na);
        for(int i=0;i<H;++i) {
            bool take=m&bit(i);
            if(take && !(f&bit(i))) return;
            f&=~bit(i);
            if(take) {
                f&=~(future(rev>>(63-i))<<i);
                rev|=bit(63-i);
                u|=bit(i);
            }
        }
        ++prefixes;
        extend(f,u,rev,pop(u));
    }

    void run(int g) {
        for(int i=g*BLOCK;i<(g+1)*BLOCK;++i)
            prefix((1664525ULL*i+1013904223ULL)&full(H));
        std::cout<<g<<" "<<p<<" "<<prefixes<<" "<<a_nodes<<" "<<total<<" "
                 <<checked<<" "<<fingerprint<<" "<<b_nodes;
        for(int j=MIN_A;j<60;++j) std::cout<<" "<<aw[j];
        std::cout<<"\n";
    }
};
} // namespace five

#ifndef FIVE_NO_MAIN
int main(int argc,char** argv) try {
    if(argc!=2) throw std::invalid_argument("usage: search group");
    int group=std::stoi(argv[1]);
    if(group<0 || group>=five::GROUPS) throw std::invalid_argument("group out of range");
    five::initialize();
    for(int p:{0,1}) five::Search(p).run(group);
    if(!std::cout) throw std::runtime_error("failed to write");
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<"\n";
    return 1;
}
#endif
