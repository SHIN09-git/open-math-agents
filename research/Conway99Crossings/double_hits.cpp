// Direct verification of the seven-vertex inequality and its equality cases.
// C++20, no inputs. See double_hits.md for the graph-theoretic steps.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <utility>
using namespace std;

int main() {
    array<pair<int,int>,21> pairs{};
    int idx=0;
    for (int i=0; i<7; ++i) for (int j=0; j<i; ++j) pairs[idx++]={i,j};
    int bounded=0, tested=0, equal9=0, equal10=0;
    array<int,15> minimum;
    minimum.fill(10000);
    for (unsigned mask=0; mask<(1u<<21); ++mask) {
        unsigned adj[7]{};
        for (unsigned t=mask; t; t&=t-1) {
            auto [i,j]=pairs[countr_zero(t)];
            adj[i] |= 1u<<j;
            adj[j] |= 1u<<i;
        }
        int d[7]{};
        for (int i=0; i<7; ++i) d[i]=popcount(adj[i]);
        if (*max_element(d,d+7)>4) continue;
        ++bounded;
        bool allowed=true;
        for (int k=0; k<7; ++k) {
            for (auto [i,j] : pairs) {
                if (d[i]!=4 || d[j]!=4 || i==k || j==k) continue;
                if (!(adj[i]&(1u<<j)) && !((adj[i]|adj[j])&(1u<<k))) allowed=false;
            }
        }
        if (!allowed) continue;
        ++tested;
        int e=popcount(mask), c=0, m=0;
        bool two=false;
        for (int a=0; a<21; ++a) {
            auto [i,j]=pairs[a];
            if (!((mask>>a)&1u)) {
                c += popcount(adj[i]&adj[j])>=2;
                continue;
            }
            if (d[i]==2 && d[j]==2) two=true;
            for (int b=0; b<a; ++b) if ((mask>>b)&1u) {
                auto [h,k]=pairs[b];
                m += i!=h && i!=k && j!=h && j!=k;
            }
        }
        int phi=-4*m;
        for (int x : d) phi += min(2,x)*(12-2*x);
        int slack=212-22*e-phi+2*int(count(d,d+7,2))-c;
        if (slack<0) throw logic_error("point inequality");
        minimum[e]=min(minimum[e],slack);
        if (slack) continue;
        if (*min_element(d,d+7)<2) throw logic_error("minimum degree");
        if (e==9 && two) ++equal9;
        else if (e==10) ++equal10;
        else throw logic_error("equality case");
    }
    cout << bounded << " graphs of maximum degree at most four, " << tested
         << " pass the independent-triple restriction.\n";
    cout << "Equality at nine: " << equal9 << ", at ten: " << equal10 << '\n';
    cout << "Minimum margins:";
    for (int v : minimum) cout << ' ' << v;
    cout << '\n';
    static_assert(22*9*106==212*99 && 6*24>2*9*7);
    cout << "Under the degree bound four, g <= 105.\n";
}
