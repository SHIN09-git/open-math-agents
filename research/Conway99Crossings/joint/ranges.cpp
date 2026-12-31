// Check the ranges outside points.py by the elementary bound in joint.md.
// No previous score files are read here.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>

namespace {
using List = std::array<int,7>;
using std::min;
using std::max;

std::set<List> degrees() {
    std::set<List> out;
    for (unsigned mask = 0; mask < (1u << 21); ++mask) {
        int e = std::popcount(mask);
        if (e > 9) continue;
        List d{}, ng{};
        int index = 0;
        for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j) {
            if (mask >> index & 1u) {
                ++d[i];
                ++d[j];
                ng[i] |= 1 << j;
                ng[j] |= 1 << i;
            }
            ++index;
        }
        std::sort(d.begin(),d.end());
        if (d.back() > 4 || (e == 9 && d.front() != 0)) continue;
        // A four-clique is an edge with two adjacent common neighbours.
        bool clique = false;
        for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j) if (ng[i] >> j & 1) {
            int common = ng[i] & ng[j];
            for (int k = 0; k < 7; ++k)
                if ((common >> k & 1) && (ng[k] & common)) clique = true;
        }
        if (!clique) out.insert(d);
    }
    return out;
}

int charge(int d, int a) {
    // excess.py, charge(6-d,a)
    int active = 12-2*d-a;
    if (active == 1 || active == 3) return 3;
    if (active == 2) return 2;
    return active%2;
}

struct Count {
    std::int64_t shapes = 0, refined = 0;
};

void verify(const List& d, std::array<Count,10>& totals) {
    int e = 0, m = 0;
    for (int v : d) {
        e += v;
        m -= v*(v-1)/2;
    }
    e /= 2;
    m += e*(e-1)/2;
    int pairs = 0;
    for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j)
        pairs += d[i]+d[j] == e+1;
    const int z = min(e,pairs);
    List a{};
    auto visit = [&](auto&& self, int i, int sum, int n03, int n23, int n26,
                     int n24, int u, int hits, int cost) -> void {
        if (i != 7) {
            int start = i && d[i] == d[i-1] ? a[i-1] : 0;
            for (int x = start; x <= 12-2*d[i]; ++x) if (x != 1) {
                a[i] = x;
                self(self,i+1,sum+x,n03+(d[i]==0 && x==3),n23+(d[i]==2 && x==3),
                     n26+(d[i]==2 && x==6),n24+(d[i]==2 && x==4),
                     u+(d[i]==2 ? max(x-4,0) : 0),hits+min(2,d[i])*x,
                     cost+charge(d[i],x));
            }
            return;
        }
        int delta = sum-42+2*e;
        if (delta < 0 || (e >= 7 && sum <= 32)) return;
        ++totals[e].shapes;
        int h = 18*n03+5*n23-3*(18*min(n03,delta)+5*min(n23,max(0,delta-n03)));
        int transfer = -26*min(n26,delta);
        int target = 38*(30-sum);
        if (3*(h+transfer) >= target) return;  // Use the old nonnegative score.
        ++totals[e].refined;
        int base = 64*m-316*e+2413-16*hits+8*u+30*delta;
        int lower = 20*max(cost,2*delta)-22*min(n24,delta)-2*z;
        for (int level : {0,1}) {
            int total = 0, high = 0;
            for (int j = 0; j < 7; ++j) if (d[j] <= level) {
                total += a[j];
                high = max(high,a[j]);
            }
            lower += (u ? 4 : 7)*max(0,2*high-total);
        }
        if (3*(base+lower+h+transfer) < target) {
            for (int j = 0; j < 7; ++j) std::cerr << d[j] << ',' << a[j] << ' ';
            throw std::logic_error("range requires another test");
        }
    };
    visit(visit,0,0,0,0,0,0,0,0,0);
}
} // namespace

int main() {
    std::array<Count,10> totals{};
    for (const auto& d : degrees()) verify(d,totals);
    for (int i = 0; i < 10; ++i)
        std::cout << i << ' ' << totals[i].shapes << ' ' << totals[i].refined << '\n';
}
