// Check grid104.md using C++20. The only input is grid104.txt.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>

namespace {
using Hist = std::map<int,int>;
using Triple = std::array<int,3>;
using Neighbours = std::array<unsigned,7>;
constexpr int degrees[]={1,2,3,4,6};
int w[7][7][11]{};
std::array<std::pair<int,int>,21> pair_of{};
int pair_id[7][7]{};

void load() {
    std::ifstream in("grid104.txt");
    for (int i : degrees) for (int j : degrees) if (i<=j) {
        int a,b;
        if (!(in>>a>>b) || a!=i || b!=j) throw std::runtime_error("weight keys");
        for (int k=0; k<=10; ++k) {
            int v;
            if (!(in>>v) || v < -1000 || v > 1000) throw std::runtime_error("weight");
            w[i][j][k]=w[j][i][k]=v;
        }
    }
    std::string extra;
    if (in>>extra) throw std::runtime_error("too many entries");
    int next=0;
    for (int i=1; i<7; ++i) for (int j=0; j<i; ++j) {
        pair_of[next]={i,j};
        pair_id[i][j]=pair_id[j][i]=next++;
    }
}

int charge(unsigned edges, const Neighbours& adj) {
    unsigned eligible=0, closed=0, choices[21]{};
    for (int f=0; f<21; ++f) if (!(edges & (1u<<f))) {
        auto [i,j]=pair_of[f];
        unsigned common=adj[i]&adj[j];
        if (std::popcount(common)>3) throw std::logic_error("common-neighbour bound");
        for (unsigned x=common; x; x&=x-1)
            for (unsigned y=x&(x-1); y; y&=y-1)
                choices[f]|=1u<<pair_id[std::countr_zero(x)][std::countr_zero(y)];
        if (choices[f]) eligible|=1u<<f;
        if (choices[f]&edges) closed|=1u<<f;
    }
    // Guess all sources using both diagonals. Such a source is never a target.
    int best=0;
    for (unsigned full=eligible; ; full=(full-1)&eligible) {
        unsigned usable=closed;
        for (unsigned x=eligible&~closed; x; x&=x-1) {
            int f=std::countr_zero(x);
            if (choices[f]&~full) usable|=1u<<f;
        }
        if (!(full&~usable)) {
            int score=7*(std::popcount(usable)+std::popcount(full))
                      +std::popcount(closed)+std::popcount(closed&full);
            best=std::max(best,score);
        }
        if (!full) break;
    }
    return best;
}

std::pair<Hist,Hist> points() {
    unsigned disjoint[21]{};
    for (int e=0; e<21; ++e) for (int f=0; f<21; ++f) {
        auto [a,b]=pair_of[e];
        auto [c,d]=pair_of[f];
        if (a!=c && a!=d && b!=c && b!=d) disjoint[e]|=1u<<f;
    }
    Hist charges, slacks;
    std::map<int,int> maxima;
    int count=0;
    for (unsigned mask=0; mask<(1u<<21); ++mask) {
        Neighbours adj{};
        for (unsigned x=mask; x; x&=x-1) {
            auto [i,j]=pair_of[std::countr_zero(x)];
            adj[i]|=1u<<j;
            adj[j]|=1u<<i;
        }
        int d[7]{}, red=0, ecount=std::popcount(mask), val=265*ecount;
        bool ok=true;
        for (int i=0; i<7; ++i) {
            d[i]=std::popcount(adj[i]);
            if (d[i]==5) ok=false;
            if (d[i]==6) ++red;
            val+=13*std::min(2,d[i])*(12-2*d[i]);
            if (d[i]==2) {
                unsigned x=adj[i];
                unsigned other=x & (x-1);
                bool triangle=(adj[std::countr_zero(x)] & other)!=0;
                val-=(triangle ? 32 : 28);
            }
        }
        if (!ok) continue;
        for (int i=0; i<7; ++i) for (int j=0; j<i; ++j) {
            if (d[i]==4 && d[j]==4 && !(adj[i]&(1u<<j)))
                if (std::popcount(adj[i]&adj[j])>3) ok=false;
        }
        if (!ok) continue;
        for (unsigned x=mask; x; x&=x-1) {
            int e=std::countr_zero(x), k=std::popcount(disjoint[e]&mask);
            auto [i,j]=pair_of[e];
            val-=26*k + w[d[i]][d[j]][k]; // Sum k = twice the number of disjoint pairs.
        }
        int b=charge(mask,adj);
        val+=b - 63*red*(ecount-7);
        if (!maxima.contains(red) || val>maxima[red]) maxima[red]=val;
        val+=59*red*(red-1);
        if (val>2529) throw std::logic_error("point mask "+std::to_string(mask));
        ++charges[b];
        ++slacks[2529-val];
        ++count;
    }
    std::cout << "Point graphs / tight: " << count << ' ' << slacks[0] << '\n';
    std::cout << "Point maxima before the intersection term:";
    for (auto [r,x] : maxima) std::cout << ' ' << r << '=' << x;
    std::cout << '\n';
    if (count!=1106813 || slacks[0]!=11361) throw std::logic_error("point tally");
    return {charges,slacks};
}

int bound(const Triple& row, const Triple& col, int price) {
    constexpr int z[]={0,13,5,0,0,0,0};
    int total=0;
    for (int j=0; j<3; ++j) {
        int f[3][11]{};
        for (int i=0; i<3; ++i) {
            if (row[i]==2 && col[j]==2) total+=8*price;
            std::fill_n(f[i],11,-100000);
            for (int k=0; k<=10; ++k) for (int x=0; x<=k; ++x) {
                int y=k-x, e=row[i]+col[j]+k-1;
                int score=w[row[i]][col[j]][k];
                bool allowed=true;
                for (int t=0; t<3; ++t) {
                    if (t!=i) {
                        score+=z[row[t]]*x;
                        if (row[t]==6) score+=63*(e-9);
                    }
                    if (t!=j) {
                        if (y>12-2*col[t]) allowed=false;
                        int sub=(row[i]==2 && col[t]==2)?price:0;
                        score+=(z[col[t]]-sub)*y;
                        if (col[t]==6) score+=63*(e-9);
                    }
                }
                if (allowed) f[i][x]=std::max(f[i][x],score);
            }
        }
        for (int k=1; k<=10; ++k) f[2][k]=std::max(f[2][k],f[2][k-1]);
        int best=-100000;
        for (int a=0; a<=10; ++a) for (int b=0; a+b<=12-2*row[2]; ++b) {
            int c=std::min(12-2*row[0]-b,12-2*row[1]-a);
            if (c>=0) best=std::max(best,f[0][a]+f[1][b]+f[2][c]);
        }
        total+=best;
    }
    return total;
}

Hist grids() {
    Hist hist;
    int count=0, priced=0;
    for (int num=0; num<15625; ++num) {
        int u=num, rhs=0;
        bool special=true;
        Triple R{},C{};
        for (auto side : {&R,&C}) {
            int reds=0;
            for (int& d : *side) {
                d=degrees[u%5];
                u/=5;
                if (d==6) ++reds;
                if (d==1) rhs+=390;
                if (d==2) rhs+=120;
            }
            rhs+=378*reds*(reds-1);
            special &= std::count(side->begin(),side->end(),2)==2 &&
                       std::count(side->begin(),side->end(),3)==1;
        }
        int price=special?2:0;
        int lhs=std::min(bound(R,C,price),bound(C,R,price));
        if (lhs>rhs) throw std::logic_error("grid number "+std::to_string(num));
        if (special) {
            if (bound(R,C,0)!=500 || lhs!=472 || rhs!=480)
                throw std::logic_error("223 example");
            ++priced;
        }
        ++hist[rhs-lhs];
        ++count;
    }
    std::cout << "Ordered grids / tight / adjusted: "
              << count << ' ' << hist[0] << ' ' << priced << '\n';
    if (count!=15625 || hist[0]!=383 || priced!=9) throw std::logic_error("grid tally");
    return hist;
}

void report(char tag, const Hist& hist) {
    for (auto [x,n] : hist) std::cout << tag << ' ' << x << ' ' << n << '\n';
}
}

int main(int argc, char** argv) {
    if (argc>2 || (argc==2 && std::string_view(argv[1])!="--slacks"))
        throw std::invalid_argument("usage: ./check104 [--slacks]");
    load();
    auto [b,p]=points();
    auto g=grids();
    if (argc==2) {
        report('B',b);
        report('P',p);
        report('G',g);
    }
    static_assert(9*265*105 - 99*2529 == 54 && 3*63==189 && 4*189==756);
    std::cout << "The local checks for at most 104 grids pass, allowing red lines.\n";
}
