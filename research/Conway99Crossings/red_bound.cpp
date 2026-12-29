// Two integer inequalities for grids with red lines allowed. See red_bound.md.
// Direct enumeration: 21 possible edges and six independently chosen degrees.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <utility>

namespace {
constexpr int weight(int a, int b) {
    if (a > b) return weight(b, a);
    if (b <= 2) return -4;
    if (b <= 4) return a <= 2 ? -17 : -5;
    return a <= 2 ? 34 : a <= 4 ? 10 : 66;
}

void points() {
    std::array<std::pair<int,int>,21> pairs{};
    int idx=0;
    for (int i=0; i<7; ++i) for (int j=0; j<i; ++j) pairs[idx++]={i,j};
    int bounded=0, checked=0, tight=0;
    std::array<int,22> margins;
    margins.fill(1000000);
    for (unsigned edges=0; edges<(1u<<21); ++edges) {
        unsigned adj[7]{};
        for (unsigned t=edges; t; t&=t-1) {
            auto [i,j]=pairs[std::countr_zero(t)];
            adj[i] |= 1u<<j;
            adj[j] |= 1u<<i;
        }
        int d[7]{};
        for (int i=0; i<7; ++i) d[i]=std::popcount(adj[i]);
        if (std::count(d,d+7,5)) continue;
        ++bounded;
        bool ok=true;
        int e=std::popcount(edges), c=0, m=0, w=0;
        for (int a=0; a<21; ++a) {
            auto [i,j]=pairs[a];
            if (!((edges>>a)&1u)) {
                if (d[i]==4 && d[j]==4)
                    for (int k=0; k<7; ++k)
                        if (i!=k && j!=k && !((adj[i]|adj[j])&(1u<<k))) ok=false;
                c+=std::popcount(adj[i]&adj[j])>=2;
                continue;
            }
            w+=weight(d[i],d[j]);
            for (int b=0; b<a; ++b) if ((edges>>b)&1u) {
                auto [h,k]=pairs[b];
                m+=i!=h && i!=k && j!=h && j!=k;
            }
        }
        if (!ok) continue;
        ++checked;
        int r=std::count(d,d+7,6), n2=std::count(d,d+7,2);
        int phi=-4*m;
        for (int x : d) phi+=std::min(2,x)*(12-2*x);
        int gamma=e==11 ? 0 : r*(r-1)/2;
        int margin=3289-329*e-5*phi-11*(phi-4*n2+2*c+8*gamma)-34*r+w;
        if (margin<0) throw std::logic_error("point inequality");
        margins[e]=std::min(margins[e],margin);
        tight+=margin==0;
    }
    std::cout << "No degree five: " << bounded << ", retained: " << checked
              << ", tight: " << tight << "\nMinimum point margins:";
    for (int m : margins) std::cout << ' ' << (m==1000000 ? -1 : m);
    std::cout << '\n';
}

void grids() {
    constexpr int values[]={1,2,3,4,6};
    int tight=0, checked=0;
    for (int code=0; code<15625; ++code) {
        int t=code, d[2][3]{}, a=0, c=0, w=0, loss=0;
        for (auto& side : d) {
            for (int& v : side) {
                v=values[t%5];
                t/=5;
            }
            for (int v : side) {
                if (v<=2) for (int u : side) a += u==6 ? 8 : u>=3 ? 2 : 0;
                if (v==6 && std::count(side,side+3,6)>1) ++c;
            }
        }
        for (int i=0; i<3; ++i) for (int j=0; j<3; ++j) {
            w+=weight(d[0][i],d[1][j]);
            if (d[0][i]!=6 || d[1][j]!=6) continue;
            for (int h=0; h<3; ++h) for (int k=0; k<3; ++k)
                if (i!=h && j!=k && (d[0][h]!=6 || d[1][k]!=6)) loss+=2;
        }
        int margin=5*a+11*loss+102*c-w;
        if (margin<0) throw std::logic_error("grid inequality");
        ++checked;
        tight+=margin==0;
    }
    std::cout << "Ordered grids: " << checked << ", tight: " << tight << '\n';
}
}

int main() {
    points();
    grids();
    static_assert(11*3289/329==109);
    std::cout << "At most 109 grids, allowing red lines.\n";
}
