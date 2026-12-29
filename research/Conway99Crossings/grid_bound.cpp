// Independent direct check of grid_bound.md. C++20, no input files.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <utility>
using namespace std;

int weight(int i, int j, int e) {
    if (i != 2 && j != 2) return 0;
    switch (i == 2 ? j : i) {
        case 1: return -60;
        case 2: return min(44,260-24*e);
        case 3: return e < 10 ? -8 : 212-24*e;
        case 4: return min(0,200-20*e);
        default: throw logic_error("degree");
    }
}

// Enumerate all labelled graphs. Count disjoint edge pairs from their masks.
void points() {
    array<pair<int,int>,21> edge{};
    int index = 0;
    for (int i=1; i<7; ++i) for (int j=0; j<i; ++j)
        edge[index++] = {i,j};
    array<unsigned,21> later{};
    for (int i=0; i<21; ++i) {
        auto [a,b] = edge[i];
        for (int j=i+1; j<21; ++j) {
            auto [c,d] = edge[j];
            if (a!=c && a!=d && b!=c && b!=d) later[i] |= 1u<<j;
        }
    }
    int count = 0, tight = 0;
    for (unsigned mask=0; mask<(1u<<21); ++mask) {
        int deg[7]{};
        for (unsigned s=mask; s; s&=s-1) {
            auto [i,j] = edge[countr_zero(s)];
            ++deg[i];
            ++deg[j];
        }
        if (*max_element(deg, deg+7)>4) continue;
        ++count;
        const int e = popcount(mask);
        int score = 460*e;
        for (int d : deg) score += 21*min(2,d)*(12-2*d);
        for (unsigned s=mask; s; s&=s-1) {
            int k = countr_zero(s);
            auto [i,j] = edge[k];
            score -= 84*popcount(mask & later[k]) + weight(deg[i],deg[j],e);
        }
        if (score>4516) throw logic_error("point inequality");
        tight += score == 4516;
    }
    cout << count << " labelled graphs, " << tight << " tight\n";
}

// Try all ordered degree assignments, retaining the 14 upper bound on e.
// Optimise the weight at each cell independently, even for impossible e.
void grids() {
    int count[22]{};
    for (unsigned code=0; code<4096; ++code) {
        int degrees[2][3]{}, a = 0, b = 0;
        for (int k=0; k<6; ++k) {
            int d = 1 + ((code >> (2*k)) & 3u);
            degrees[k/3][k%3] = d;
            if (d<=2) b += 3*(12-2*d);
        }
        for (const auto& side : degrees) {
            int budget = 0;
            for (int d : side) budget += 12-2*d;
            for (int d : side) if (d<=2) a += max(0, 36-6*d-budget);
        }
        for (int i : degrees[0]) for (int j : degrees[1]) b -= 2*(11-i-j);
        bool found = false;
        for (int s=0; s<=21; ++s) {
            int left = (21-s)*a+s*b;
            for (int i : degrees[0]) for (int j : degrees[1]) {
                int upper = -10000;
                for (int e=0; e<=14; ++e)
                    upper = max(upper,weight(i,j,e)+2*s*(e-10));
                left -= upper;
            }
            if (left>=0) {
                ++count[s];
                found = true;
                break;
            }
        }
        if (!found) throw logic_error("grid inequality");
    }
    for (int s=0; s<=21; ++s) if (count[s])
        cout << count[s] << " ordered templates at first working s = " << s << '\n';
}

int main() {
    points();
    grids();
    static_assert(99*4516 < 9*460*108);
    cout << "Under the degree bound four, g <= " << 99*4516/(9*460) << ".\n";
}
