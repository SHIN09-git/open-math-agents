// Direct check of grid107.md. Run in the directory containing grid107.txt.
// C++20 with no test framework or mathematical software.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>

namespace {
using Triple = std::array<int,3>;
constexpr int degree[] = {1,2,3,4,6};
int w[7][7][11]{};

void load_weights() {
    std::ifstream in("grid107.txt");
    for (int i : degree) for (int j : degree) if (i<=j) {
        int a, b;
        if (!(in>>a>>b) || a!=i || b!=j) throw std::runtime_error("weight keys");
        for (int k=0; k<=10; ++k) {
            int t;
            if (!(in>>t) || t < -1000 || t > 1000) throw std::runtime_error("weight");
            w[i][j][k]=w[j][i][k]=t;
        }
    }
    std::string extra;
    if (in>>extra) throw std::runtime_error("extra weights");
}

void points() {
    std::array<std::pair<int,int>,21> pairs{};
    int index=0;
    for (int i=0; i<7; ++i) for (int j=0; j<i; ++j) pairs[index++]={i,j};
    // For each edge store the ten potential edges avoiding its two ends.
    unsigned avoids[21]{};
    for (int a=0; a<21; ++a) for (int b=0; b<21; ++b) {
        auto [i,j]=pairs[a];
        auto [h,k]=pairs[b];
        if (i!=h && i!=k && j!=h && j!=k) avoids[a]|=1u<<b;
    }
    int retained=0, tight=0;
    std::array<int,8> small_max;
    small_max.fill(-10000);
    for (unsigned mask=0; mask<(1u<<21); ++mask) {
        unsigned adj[7]{};
        for (unsigned t=mask; t; t&=t-1) {
            auto [i,j]=pairs[std::countr_zero(t)];
            adj[i]|=1u<<j;
            adj[j]|=1u<<i;
        }
        int d[7]{}, e=std::popcount(mask), r=0, n2=0, phi=0, weight=0, c=0;
        bool ok=true;
        for (int i=0; i<7; ++i) {
            d[i]=std::popcount(adj[i]);
            if (d[i]==5) ok=false;
            r+=d[i]==6;
            n2+=d[i]==2;
            phi+=std::min(2,d[i])*(12-2*d[i]);
        }
        if (!ok) continue;
        for (int a=0; a<21; ++a) {
            auto [i,j]=pairs[a];
            if ((mask>>a)&1u) {
                int k=std::popcount(mask&avoids[a]);
                weight+=w[d[i]][d[j]][k];
                phi-=2*k;  // Each unordered pair of disjoint edges occurs twice.
            } else {
                c+=std::popcount(adj[i]&adj[j])>=2;
                if (d[i]==4 && d[j]==4)
                    for (int h=0; h<7; ++h)
                        if (i!=h && j!=h && !((adj[i]|adj[j])&(1u<<h))) ok=false;
            }
        }
        if (!ok) continue;
        ++retained;
        int small=22*e+phi-2*n2+c;
        small_max[r]=std::max(small_max[r],small);
        int score=100*e+phi+3*(phi-4*n2+2*c)+10*r-weight;
        if (small>212+15*r || score>981) throw std::logic_error("point inequality");
        tight+=score==981;
    }
    if (retained!=1106813 || tight!=7875) throw std::logic_error("point counts");
    std::cout << "Retained labeled graphs: " << retained << ", tight at 981: " << tight
              << "\nMaximum small-case scores by red count:";
    for (int i=0; i<8; ++i) if (small_max[i]!=-10000)
        std::cout << ' ' << i << '=' << small_max[i];
    std::cout << '\n';
}

int columns(const Triple& rows, const Triple& cols) {
    int sum=0;
    for (int j=0; j<3; ++j) {
        int gain[3][11]{};
        for (int i=0; i<3; ++i) {
            std::fill_n(gain[i],11,-100000);
            for (int k=0; k<=10; ++k) for (int x=0; x<=k; ++x) {
                int s=w[rows[i]][cols[j]][k];
                bool ok=true;
                for (int h=0; h<3; ++h) {
                    if (h!=i) {
                        if (rows[h]==6 && x) ok=false;
                        if (rows[h]<=2) s+=x;
                    }
                    if (h!=j) {
                        if (cols[h]==6 && k!=x) ok=false;
                        if (cols[h]<=2) s+=k-x;
                    }
                }
                if (ok) gain[i][x]=std::max(gain[i][x],s);
            }
        }
        // The third count is bounded above by the first two tip constraints.
        // Prefix maxima allow all its admissible values, including zero.
        for (int k=1; k<=10; ++k) gain[2][k]=std::max(gain[2][k],gain[2][k-1]);
        int best=-100000;
        for (int a=0; a<=10; ++a) for (int b=0; b<=10; ++b) {
            if (a+b>12-2*rows[2]) continue;
            int limit=std::min(12-2*rows[0]-b,12-2*rows[1]-a);
            if (limit>=0) best=std::max(best,gain[0][a]+gain[1][b]+gain[2][limit]);
        }
        sum+=best;
    }
    return sum;
}

void grids() {
    int ordinary=0, special=0, equal=0;
    for (int code=0; code<15625; ++code) {
        int t=code, rhs=0, full=0;
        Triple rows{}, cols{};
        for (Triple* side : {&rows,&cols}) {
            int red=0;
            for (int& d : *side) {
                d=degree[t%5];
                t/=5;
                if (d<=2) rhs+=3*(12-2*d);
                red+=d==6;
            }
            if (red>=2) {
                rhs+=30*red;
                ++full;
            }
        }
        if (full==2) {
            ++special;
            continue;
        }
        ++ordinary;
        int maximum=std::min(columns(rows,cols),columns(cols,rows));
        if (maximum>rhs) throw std::logic_error("grid inequality");
        equal+=maximum==rhs;
    }
    if (ordinary!=15456 || special!=169 || equal!=102) throw std::logic_error("grid counts");
    std::cout << "Ordinary ordered grids: " << ordinary << ", special: " << special
              << ", tight in the ordinary case: " << equal << '\n';
}
}

int main() {
    load_weights();
    points();
    grids();
    static_assert((99*212+45*6)/(22*9)==107 && 11*981/100==107);
    std::cout << "At most 107 grids, with red lines allowed.\n";
}
