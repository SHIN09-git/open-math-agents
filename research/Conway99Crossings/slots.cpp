// C++20. Direct check of the unsimplified inequality in slots.md.
// The --hist output counts labelled graphs by (e, 3 n_1 + 2(c+s) + a).
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string_view>
#include <utility>
using namespace std;

int main(int argc, char** argv) {
    bool table = argc == 2 && string_view(argv[1]) == "--hist";
    if (argc != 1 && !table) throw invalid_argument("usage: slots [--hist]");
    array<pair<int,int>,21> pairs{};
    int k = 0;
    for (int j=1; j<7; ++j) for (int i=0; i<j; ++i) pairs[k++] = {i,j};
    map<pair<int,int>,int> hist;
    int valid = 0, tight = 0;
    for (unsigned mask=0; mask<(1u<<21); ++mask) {
        unsigned adj[7]{};
        int m = 0;
        for (auto rest=mask; rest; rest &= rest-1) {
            auto [i,j] = pairs[countr_zero(rest)];
            adj[i] |= 1u<<j;
            adj[j] |= 1u<<i;
            for (auto more=rest&(rest-1); more; more &= more-1) {
                auto [x,y] = pairs[countr_zero(more)];
                m += i!=x && i!=y && j!=x && j!=y;
            }
        }
        int d[7]{}, phi = -4*m;
        for (int i=0; i<7; ++i) {
            d[i] = popcount(adj[i]);
            phi += min(2,d[i])*(12-2*d[i]);
        }
        if (*max_element(d,d+7)>4) continue;
        int c = 0, s = 0, a = 0;
        bool keep = true;
        for (auto [i,j] : pairs) {
            if (adj[i] & (1u<<j)) continue;
            unsigned common = adj[i] & adj[j];
            if (popcount(common)>3) {
                keep = false;
                break;
            }
            if (popcount(common)<2) continue;
            ++c;
            bool closed = false;
            int twins = 0;
            for (auto bits=common; bits; bits &= bits-1) {
                int x = countr_zero(bits);
                twins += d[x]==2;
                if (adj[x] & common) closed = true;
            }
            s += max(0,twins-1);
            a += closed;
        }
        if (!keep) continue;
        ++valid;
        int e = popcount(mask);
        int n1 = static_cast<int>(count(d,d+7,1));
        int n2 = static_cast<int>(count(d,d+7,2));
        int cost = 58*e+3*phi-12*n2+4*(c+s)+2*a;
        if (cost>552) throw logic_error("point inequality");
        int value = 3*n1+2*(c+s)+a;
        if (cost != 2*(56*e-3*e*e+value)) throw logic_error("simplification");
        tight += cost==552;
        ++hist[{e,value}];
    }
    if (table) {
        for (auto [key,n] : hist)
            cout << key.first << ' ' << key.second << ' ' << n << '\n';
    } else {
        cout << valid << " labelled graphs, " << tight << " tight.\n";
        cout << "Grid upper bound without red lines: " << (99*552)/(9*58) << '\n';
    }
    static_assert(99*552-9*58*104 == 360 && 9*58*105-99*552 == 162);
}
