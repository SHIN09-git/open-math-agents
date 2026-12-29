// Verify grid105.md with C++20. Run beside grid105.txt.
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
constexpr int degrees[] = {1,2,3,4,6};
using Triple = std::array<int,3>;
using Histogram = std::map<int,int>;
int w[7][7][11]{};

void load() {
    std::ifstream input("grid105.txt");
    for (int i : degrees) for (int j : degrees) if (i<=j) {
        int x, y;
        if (!(input>>x>>y) || x!=i || y!=j) throw std::runtime_error("weight keys");
        for (int k=0; k<=10; ++k) {
            int a;
            if (!(input>>a) || a < -1000 || a > 1000) throw std::runtime_error("weight");
            w[i][j][k]=w[j][i][k]=a;
        }
    }
    std::string extra;
    if (input>>extra) throw std::runtime_error("extra weights");
}

Histogram points() {
    std::array<std::pair<int,int>,21> pairs{};
    int idx=0;
    for (int i=0; i<7; ++i) for (int j=0; j<i; ++j) pairs[idx++]={i,j};
    unsigned away[21]{};
    for (int a=0; a<21; ++a) for (int b=0; b<21; ++b) {
        auto [i,j]=pairs[a];
        auto [x,y]=pairs[b];
        if (x!=i && x!=j && y!=i && y!=j) away[a]|=1u<<b;
    }

    Histogram hist, maxima;
    int kept=0;
    for (unsigned mask=0; mask<(1u<<21); ++mask) {
        unsigned adj[7]{};
        for (unsigned t=mask; t; t&=t-1) {
            auto [i,j]=pairs[std::countr_zero(t)];
            adj[i]|=1u<<j;
            adj[j]|=1u<<i;
        }
        int e=std::popcount(mask), d[7]{}, r=0, lhs=40*e;
        bool ok=true;
        for (int i=0; i<7; ++i) {
            d[i]=std::popcount(adj[i]);
            if (d[i]==5) ok=false;
            r+=d[i]==6;
            lhs+=2*std::min(2,d[i])*(12-2*d[i])-4*(d[i]==2);
        }
        if (!ok) continue;
        lhs-=2*r*(e-2);
        for (int a=0; a<21; ++a) {
            auto [i,j]=pairs[a];
            if ((mask>>a)&1u) {
                int k=std::popcount(mask & away[a]);
                // Sum k = twice the number of unordered disjoint edge pairs.
                lhs-=4*k+w[d[i]][d[j]][k];
            } else {
                if (std::popcount(adj[i]&adj[j])>=2) lhs+=2;
                if (d[i]==4 && d[j]==4)
                    for (int h=0; h<7; ++h)
                        if (h!=i && h!=j && !((adj[i]|adj[j])&(1u<<h))) ok=false;
            }
        }
        if (!ok) continue;
        if (lhs>385) throw std::logic_error("point mask "+std::to_string(mask));
        ++kept;
        ++hist[385-lhs];
        if (!maxima.contains(r) || maxima[r]<lhs) maxima[r]=lhs;
    }
    std::cout << "Point graphs / tight: " << kept << ' ' << hist[0]
              << "\nPoint maxima by red count:";
    for (auto [r,val] : maxima) std::cout << ' ' << r << '=' << val;
    std::cout << '\n';
    if (kept!=1106813 || hist[0]!=50883) throw std::logic_error("point tally");
    return hist;
}

// For each column fix x in the three cells. Each y is free subject to
// x+y <= 10 and the red-line condition. Enforce all three row tip caps.
int by_columns(const Triple& row, const Triple& col) {
    int total=0;
    for (int j=0; j<3; ++j) {
        int f[3][11]{};
        for (int i=0; i<3; ++i) {
            std::fill_n(f[i],11,-1000000);
            for (int k=0; k<=10; ++k) for (int x=0; x<=k; ++x) {
                int y=k-x, e=k+row[i]+col[j]-1;
                int score=w[row[i]][col[j]][k];
                bool ok=true;
                for (int h=0; h<3; ++h) {
                    if (h!=i) {
                        if (row[h]==6) {
                            if (x) ok=false;
                            score+=2*(e-9);
                        }
                        if (row[h]<=2) score+=x*(3-row[h]);
                    }
                    if (h!=j) {
                        if (col[h]==6) {
                            if (y) ok=false;
                            score+=2*(e-9);
                        }
                        if (col[h]<=2) score+=y*(3-col[h]);
                    }
                }
                if (ok) f[i][x]=std::max(f[i][x],score);
            }
        }
        for (int k=1; k<=10; ++k) f[2][k]=std::max(f[2][k-1],f[2][k]);
        int best=-1000000;
        for (int a=0; a<=10; ++a) for (int b=0; b<=10; ++b) {
            if (a+b>12-2*row[2]) continue;
            int c=std::min(12-2*row[0]-b,12-2*row[1]-a);
            if (c>=0) best=std::max(best,f[0][a]+f[1][b]+f[2][c]);
        }
        total+=best;
    }
    return total;
}

Histogram grids() {
    Histogram hist;
    int count=0;
    for (int num=0; num<15625; ++num) {
        int t=num, rhs=0, correction=0;
        Triple row{}, col{};
        for (Triple* side : {&row,&col}) {
            int red=0;
            for (int& d : *side) {
                d=degrees[t%5];
                t/=5;
                red+=d==6;
                if (d==1) rhs+=60;
                if (d==2) rhs+=24;
            }
            if (red==1) {
                for (int d : *side) if (d!=6) correction+=4-d;
            } else if (red==2) {
                for (int d : *side) {
                    if (d==3) rhs+=72;
                    if (d==4) rhs+=48;
                }
            } else if (red==3) correction-=24;
        }
        int lhs=std::min(by_columns(row,col),by_columns(col,row))+8*correction;
        if (lhs>rhs) throw std::logic_error("grid number "+std::to_string(num));
        ++hist[rhs-lhs];
        ++count;
    }
    std::cout << "Ordered grids / tight: " << count << ' ' << hist[0] << '\n';
    if (count!=15625 || hist[0]!=304) throw std::logic_error("grid tally");
    return hist;
}
}

int main(int argc, char** argv) {
    if (argc>2 || (argc==2 && std::string_view(argv[1])!="--slacks"))
        throw std::invalid_argument("usage: ./check105 [--slacks]");
    load();
    Histogram p=points(), g=grids();
    if (argc==2) {
        for (auto [s,n] : p) std::cout << "P " << s << ' ' << n << '\n';
        for (auto [s,n] : g) std::cout << "G " << s << ' ' << n << '\n';
    }
    static_assert(99*385==38115 && 360*106-38115==45);
    std::cout << "The local checks for at most 105 grids pass, allowing red lines.\n";
}
