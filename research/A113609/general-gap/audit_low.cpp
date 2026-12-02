#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>

// Independent check for prime-power bases. A signed x combines both gaps
// because e and f are odd: (-x)^e+2 = -(x^e-2).
using I = std::int64_t;
using U = std::uint64_t;
using Table = std::vector<unsigned char>;
constexpr unsigned last_prime = 997;
constexpr I first_filter = 103 * 109 * 127;

static bool prime(unsigned q) {
    if (q < 2) return false;
    for (unsigned t=2; t*t<=q; ++t)
        if (q%t==0) return false;
    return true;
}

static unsigned power(unsigned x, unsigned e, unsigned m) {
    unsigned v=1;
    for (unsigned k=0; k<e; ++k) v=v*x%m;
    return v;
}

static Table units(unsigned m, unsigned e, unsigned f) {
    Table targets(m), ok(m);
    for (unsigned y=0; y<m; ++y)
        if (std::gcd(y,m)==1) targets[power(y,f,m)]=1;
    for (unsigned x=0; x<m; ++x)
        ok[x]=std::gcd(x,m)==1 && targets[(power(x,e,m)+2)%m];
    return ok;
}

struct Wheel {
    I modulus=1;
    std::vector<I> residues{0};
};

// Return sorted s mod W such that scale*s is allowed at every factor of W.
static Wheel wheel(const std::vector<unsigned>& factors, I scale, unsigned e, unsigned f) {
    Wheel w;
    for (unsigned m : factors) {
        assert(std::gcd(scale,I(m))==1 && std::gcd(w.modulus,I(m))==1);
        const auto ok=units(m,e,f);
        Table pass(m);
        for (unsigned j=0; j<m; ++j) pass[j]=ok[(scale%m)*j%m];
        std::vector<I> next;
        next.reserve(w.residues.size()*std::count(pass.begin(),pass.end(),1));
        for (unsigned j=0; j<m; ++j) {
            const I offset=w.modulus*j;
            for (I s : w.residues)
                if (pass[(offset+s)%m]) next.push_back(offset+s);
        }
        w.modulus*=m;
        w.residues.swap(next);
    }
    return w;
}

static I floor_div(I a, I m) { return a/m-(a%m<0); }
static I residue(I a, I m) { I t=a%m; return t<0 ? t+m : t; }

static void check_low(const mpz_class& high, unsigned e, unsigned f,
                      const std::vector<unsigned>& first, const std::vector<unsigned>& second) {
    mpz_class root, endpoint=high+2, inv;
    mpz_root(root.get_mpz_t(),endpoint.get_mpz_t(),e);
    const I bound=root.get_si();
    const auto A=wheel(first,1,e,f), B=wheel(second,A.modulus,e,f);
    if (!mpz_invert(inv.get_mpz_t(),mpz_class(A.modulus).get_mpz_t(),mpz_class(B.modulus).get_mpz_t()))
        throw std::logic_error("noncoprime wheels");
    const I inverse=inv.get_si();
    // The k interval then meets at most two pieces of the cyclic second wheel.
    if (2*bound/A.modulus+1 >= B.modulus) throw std::logic_error("second wheel too small");

    std::vector<std::pair<unsigned,Table>> filters;
    for (unsigned q=3; q<=last_prime; ++q)
        if (prime(q)) filters.emplace_back(q,units(q,e,f));
    const auto t1=units(103,e,f), t2=units(109,e,f), t3=units(127,e,f);
    Table fast(first_filter);
    for (I t=0; t<first_filter; ++t) fast[t]=t1[t%103] && t2[t%109] && t3[t%127];

    U pairs=0, controls=0, tested=0, hits=0;
    #pragma omp parallel for schedule(static) reduction(+:pairs,controls,tested,hits)
    for (std::size_t i=0; i<A.residues.size(); ++i) {
        const I a=A.residues[i], kmin=-floor_div(bound+a,A.modulus), kmax=floor_div(bound-a,A.modulus);
        if (kmin>kmax) continue;
        const I shift=(__int128(a)*inverse)%B.modulus;
        const I lo=residue(shift+kmin,B.modulus), hi=lo+(kmax-kmin);
        auto visit=[&](I lower, I upper, I wrap) {
            auto it=std::lower_bound(B.residues.begin(),B.residues.end(),lower);
            auto end=std::upper_bound(it,B.residues.end(),upper);
            pairs+=static_cast<U>(end-it);
            for (;it!=end;++it) {
                const I x=a+A.modulus*(kmin+(*it+wrap-lo));
                if (!fast[residue(x,first_filter)]) continue;
                bool passes=true;
                for (const auto& [q,table] : filters) {
                    if (!table[residue(x,q)]) { passes=false; break; }
                }
                if (!passes) continue;
                if (x==-1) { ++controls; continue; }
                ++tested;
                mpz_class v, w, y;
                mpz_ui_pow_ui(v.get_mpz_t(),std::abs(x),e);
                w=x<0 ? mpz_class(v-2) : mpz_class(v+2);
                if (w>0 && std::min(v,w)>=1000000 && std::min(v,w)<=high
                    && mpz_root(y.get_mpz_t(),w.get_mpz_t(),f)) ++hits;
            }
        };
        visit(lo,std::min(hi,B.modulus-1),0);
        if (hi>=B.modulus) visit(0,hi-B.modulus,B.modulus);
    }
    std::cout<<"e="<<e<<" f="<<f<<" signed_bound="<<bound<<" CRT_pairs="<<pairs
             <<" control_minus_one="<<controls<<" other_survivors="<<tested<<" hits="<<hits<<std::endl;
    if (controls!=1 || hits) throw std::runtime_error("unexpected signed result");
}

int main() {
    mpz_class high;
    mpz_ui_pow_ui(high.get_mpz_t(),10,80);
    // If either prime is small, enumerate its powers directly on both sides.
    U tests=0, hits=0;
    for (unsigned p=2; p<=last_prime; ++p) if (prime(p)) {
        for (mpz_class v=mpz_class(p)*p; v<=high+2; v*=p) {
            for (int d : {-2,2}) {
                mpz_class w=v+d;
                if (std::min(v,w)<1000000 || std::min(v,w)>high) continue;
                ++tests;
                if (mpz_perfect_power_p(w.get_mpz_t())) ++hits;
            }
        }
    }
    std::cout<<"either prime <= "<<last_prime<<": tests="<<tests<<" hits="<<hits<<std::endl;
    if (hits) return 1;
    check_low(high,5,3,{2,9,5,7,13,19,37,43,67,73},{31,79,97,151,331});
    check_low(high,7,3,{2,9,5,7,13,19,31},{37,61,67,73});
    check_low(high,7,5,{2,25,11,31,41},{61,71,101,131});
}
