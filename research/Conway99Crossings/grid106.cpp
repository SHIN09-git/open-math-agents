// Check both certificates of grid106.md. Also run density/dense --opposite.
// Compile as C++20 and run in the directory containing the grid106 folder.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>

namespace {
using Triple = std::array<int,3>;
using Key = std::array<int,5>;
constexpr int degrees[] = {1,2,3,4,6};

struct Tally {
    int count=0, least=std::numeric_limits<int>::max(), equal=0;
    void add(int slack) {
        if (slack<0) throw std::logic_error("negative slack " + std::to_string(slack));
        ++count;
        least=std::min(least,slack);
        equal+=slack==0;
    }
    void report(const std::string& name, int expected, int tight, int minimum) const {
        std::cout << name << " / labeled / minimum slack / tight: "
                  << count << ' ' << least << ' ' << equal << '\n';
        if (count!=expected || least!=minimum || equal!=tight)
            throw std::logic_error("tally differs");
    }
};

int code(Triple t) {
    std::sort(t.begin(),t.end());
    return 100*t[0]+10*t[1]+t[2];
}

class Check {
    const bool small;
    const std::string name;
    const int alpha, beta, b, c, rho, sigma, joint;
    int z[7]{};
    int w[7][7][11]{};
    std::map<Key,int> prices;
    std::set<Key> used;

    void load() {
        std::string prefix="grid106/"+name;
        std::ifstream cells(prefix+"_cells.txt");
        for (int i : degrees) for (int j : degrees) if (i<=j) {
            int a, h;
            if (!(cells>>a>>h) || a!=i || h!=j) throw std::runtime_error("cell keys");
            for (int k=0; k<=10; ++k) {
                int value;
                if (!(cells>>value) || value < -100000 || value > 100000)
                    throw std::runtime_error("cell weight");
                w[i][j][k]=w[j][i][k]=value;
            }
        }
        std::string extra;
        if (cells>>extra) throw std::runtime_error("extra cell weights");
        std::ifstream tips(prefix+"_tips.txt");
        const int n=small ? 107 : 471;
        for (int i=0; i<n; ++i) {
            Key k;
            int price;
            for (int& j : k) if (!(tips>>j)) throw std::runtime_error("tip key");
            if (!(tips>>price) || price<1 || price>10000 || !prices.emplace(k,price).second)
                throw std::runtime_error("tip price");
        }
        if (tips>>extra) throw std::runtime_error("extra tips");
    }

    void points() const {
        std::array<std::pair<int,int>,21> pairs{};
        int index=0;
        for (int i=0; i<7; ++i) for (int j=0; j<i; ++j) pairs[index++]={i,j};
        unsigned avoids[21]{};
        for (int a=0; a<21; ++a) for (int h=0; h<21; ++h) {
            auto [i,j]=pairs[a];
            auto [x,y]=pairs[h];
            if (x!=i && x!=j && y!=i && y!=j) avoids[a]|=1u<<h;
        }
        Tally tally;
        std::array<int,8> by_red{};
        by_red.fill(std::numeric_limits<int>::min());
        for (unsigned mask=0; mask<(1u<<21); ++mask) {
            unsigned adj[7]{};
            for (unsigned t=mask; t; t&=t-1) {
                auto [i,j]=pairs[std::countr_zero(t)];
                adj[i]|=1u<<j;
                adj[j]|=1u<<i;
            }
            int d[7]{}, n[7]{}, phi=0;
            for (int i=0; i<7; ++i) {
                d[i]=std::popcount(adj[i]);
                ++n[d[i]];
                phi+=std::min(2,d[i])*(12-2*d[i]);
            }
            if (n[5]) continue;
            bool ok=true;
            int common=0, value=0;
            for (int a=0; a<21; ++a) {
                auto [i,j]=pairs[a];
                if (mask & (1u<<a)) {
                    int k=std::popcount(mask & avoids[a]);
                    value+=w[d[i]][d[j]][k];
                    phi-=2*k;  // Every disjoint pair is visited in both orders.
                } else {
                    common+=std::popcount(adj[i]&adj[j])>=2;
                    if (d[i]==4 && d[j]==4)
                        for (int h=0; h<7; ++h)
                            if (h!=i && h!=j && !((adj[i]|adj[j])&(1u<<h))) ok=false;
                }
            }
            if (!ok) continue;
            if (!small && n[2]==4 && n[4]==2 && n[6]==1) --common;
            int lhs=alpha*std::popcount(mask)+(b+c)*phi-4*c*n[2]+2*c*common
                    +rho*n[6]-value;
            by_red[n[6]]=std::max(by_red[n[6]],lhs-beta);
            lhs-=sigma*n[6]+joint*(n[6]==2);
            if (lhs>beta) throw std::logic_error("point mask " + std::to_string(mask));
            tally.add(beta-lhs);
        }
        if (small) {
            std::cout << "S: maximum excess before red correction:";
            for (int r=0; r<=7; ++r)
                if (by_red[r]!=std::numeric_limits<int>::min())
                    std::cout << ' ' << r << '=' << by_red[r];
            std::cout << '\n';
        }
        tally.report(name+" points",1106813,small ? 35091 : 105,0);
    }

    void grids() {
        Tally tally;
        for (int num=0; num<15625; ++num) {
            int t=num, rhs=0, sides=0;
            Triple a[2]{};
            for (auto& side : a) {
                int red=0;
                for (int& d : side) {
                    d=degrees[t%5];
                    t/=5;
                    red+=d==6;
                    rhs+=z[d]*3*std::min(2,d)*(12-2*d)/d;
                }
                if (red>=2) {
                    rhs+=3*rho*red;
                    ++sides;
                }
            }
            if (!small && sides==2) continue;
            // Keep both triples in their original orders. Map only the tip
            // keys to the orientation of the certificate.
            int r=code(a[0]), s=code(a[1]);
            int price[2][3][3]{};
            int lhs=0;
            for (int side : {0,1}) for (int i=0; i<3; ++i) for (int j=0; j<3; ++j) {
                int own=a[side][i], across=a[1-side][j];
                Key key{std::min(r,s),std::max(r,s),side^(r>s),own,across};
                int& v=price[side][i][j];
                if (auto it=prices.find(key); it!=prices.end()) {
                    used.insert(key);
                    v=it->second;
                }
                lhs+=v*(12-2*own);
            }
            for (int i=0; i<3; ++i) for (int j=0; j<3; ++j) {
                int best=std::numeric_limits<int>::min();
                for (int x=0; x<=10; ++x) for (int y=0; x+y<=10; ++y) {
                    int score=w[a[0][i]][a[1][j]][x+y];
                    bool ok=true;
                    for (int h=0; h<3; ++h) {
                        if (h!=i && x) {
                            int d=a[0][h];
                            if (d==6) ok=false;
                            score+=x*(z[d]-price[0][h][j]);
                        }
                        if (h!=j && y) {
                            int d=a[1][h];
                            if (d==6) ok=false;
                            score+=y*(z[d]-price[1][h][i]);
                        }
                    }
                    if (ok) best=std::max(best,score);
                }
                lhs+=best;
            }
            if (lhs>rhs) throw std::logic_error("grid number " + std::to_string(num));
            tally.add(rhs-lhs);
        }
        if (used.size()!=prices.size()) throw std::logic_error("unused tip price");
        tally.report(name+" grids",small ? 15625 : 15456,small ? 2081 : 0,small ? 0 : 9);
    }

public:
    explicit Check(bool first) :
        small(first), name(small ? "small" : "bound"), alpha(small ? 80 : 100000),
        beta(small ? 768 : 972693), b(small ? 2 : 1597), c(small ? 2 : 3506),
        rho(small ? 0 : 7840), sigma(small ? 40 : 0), joint(small ? 32 : 0) {
        z[1]=small ? 2 : 5103;
        z[2]=b;
        z[4]=small ? 0 : 790;
        load();
    }

    void run() {
        for (int i : degrees)
            if (z[i]<0 || z[i]>b+c) throw std::logic_error("line coefficient");
        points();
        grids();
        if (small) {
            // With at most two red lines there is at most one intersection.
            if (sigma<0 || joint<0 || 99*beta+6*sigma+joint>=9*alpha*106)
                throw std::logic_error("two red lines");
            // At most half the red incidences can give distinct double points.
            if (c<=0 || sigma<=0 || 99*beta+18*sigma+9*joint!=9*alpha*107)
                throw std::logic_error("exceptional case");
            // Under equality see the involution constructed in grid106.md.
            static_assert((90-14+4*(9-1))%7!=0);
        } else if (sigma!=0 || joint!=0 || 11*beta>=107*alpha) {
            throw std::logic_error("ordinary case");
        }
    }
};
}

int main() {
    Check(true).run();
    Check(false).run();
    std::cout << "Local inequalities hold for 106 grids, or 105 with at most two red lines.\n";
}
