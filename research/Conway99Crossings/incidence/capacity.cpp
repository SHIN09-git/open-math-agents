// Independent integer check for capacity.md. Run from the incidence directory.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using U = unsigned;
using I = int64_t;

void check(bool ok, const string& why) {
    if (!ok) throw runtime_error(why);
}

#include "deficits.hpp"
#include "oriented.hpp"
#include "odd.hpp"
#include "mates.hpp"
#include "cuts.hpp"

namespace capacity {
using deficits::Shape;
using deficits::Test;
constexpr U bit(int i) {
    return 1u << i;
}
constexpr int inf = 1000;
int separate = 0, four = 0;

int weighted(const Test& q) {
    int e = cuts::refine(q);
    if (e == mates::impossible) return inf;
    if (q.shape == Shape{{{0, 0}, {0, 4}, {2, 4}, {2, 4}, {2, 8}, {4, 4}, {4, 4}}} ||
        q.shape == Shape{{{0, 0}, {0, 4}, {2, 4}, {2, 4}, {3, 6}, {3, 6}, {4, 4}}})
        e = max(e, 6);
    if (q.shape == Shape{{{0, 0}, {1, 4}, {1, 4}, {2, 4}, {2, 8}, {4, 4}, {4, 4}}}) e = max(e, 8);

    U low[2]{};
    for (int i = 0; i < 7; i++)
        for (int h = 0; h < 2; h++)
            if (q.shape[i].first <= h) low[h] |= bit(i);

    int s = 0, z = 0;
    for (int i = 0; i < 7; ++i) {
        U both = 0, once = 0, mixed = 0;
        for (int j : q.ng[i]) {
            if (q.t[j][i] == 2) both |= bit(j);
            if (q.t[j][i] == 1) once |= bit(j);
            if (q.t[i][j] == 1) mixed |= bit(j);
        }
        const bool force = q.shape[i].second == 2 && popcount(once) == 2 && once == mixed;
        int best = inf, conditional = inf;
        for (U sub = once;; sub = (sub - 1) & once) {
            U left = both | sub, right = both | (once ^ sub);
            if (popcount(left) != 1 && popcount(right) != 1) {
                int price = 0;
                for (U mask : low)
                    price += (popcount(left & mask) == 1) + (popcount(right & mask) == 1);
                best = min(best, price);
                if (!force || popcount(sub) == 1) conditional = min(conditional, price);
            }
            if (!sub) break;
        }
        if (best == inf) return inf;
        s += best;
        z += conditional;
    }
    if (!e) {
        separate += z > s;
        return min(2 * z, 10 + 2 * s);
    }
    const Shape special{{{0, 2}, {0, 2}, {2, 4}, {2, 6}, {2, 6}, {4, 4}, {4, 4}}};
    if (q.shape == special && e < 8) {
        check(e == 6 && s == 4 &&
                  cuts::matches(
                      q,
                      {111, 211, 302, 402, 502, 602, 1211, 1302, 1402, 1502, 1602, 2311, 2411, 3411},
                      false),
              "four mixed pairs");
        ++four;
        return min(5 * 6 + 2 * 8, 5 * 8 + 2 * 4);
    }
    return 5 * e + 2 * s;
}

I assignments = 0, lookups = 0, tight = 0;
int minimum = inf;

// No cost-based pruning. Generate the a's in descending order of grid degree.
struct Point {
    int degrees[7]{}, a[7]{}, demand[128]{}, total[128]{}, edges = 0, base = 0;
    U ng[7]{};

    int singles(int threshold) const {
        int sum = 0, high = 0, first = -1, second = -1, count = 0;
        for (int i = 0; i < 7 && degrees[i] <= threshold; ++i) {
            if (!a[i]) continue;
            ++count;
            sum += a[i];
            high = max(high, a[i]);
            second = first;
            first = i;
        }
        int s = max(0, 2 * high - sum);
        if (count == 2 && (ng[first] & bit(second))) s = max(s, 2 + (sum & 1));
        return s;
    }

    void evaluate(int n, int fees, int hits) const {
        ++assignments;
        const int excess = n - demand[127];
        int margin = base + 9 * excess - 4 * hits;
        int k = 5 * max(fees, 2 * excess) + 2 * (singles(0) + singles(1));
        if (margin + k <= 0) {
            ++lookups;
            Shape shape{};
            for (int i = 0; i < 7; ++i) shape[i] = {degrees[i], a[i]};
            sort(shape.begin(), shape.end());
            auto it = deficits::surplus.find(shape);
            if (it != deficits::surplus.end()) {
                if (it->second < 0) return;
                k = max(k, it->second);
            }
        }
        if (margin + k < 0) {
            ostringstream msg;
            msg << "negative point margin " << margin + k;
            for (int i = 0; i < 7; i++) msg << ' ' << degrees[i] << a[i];
            throw runtime_error(msg.str());
        }
        tight += margin + k == 0;
        minimum = min(minimum, margin + k);
    }

    void assign(int i, U low, U zero, int fees, int hits) {
        U assigned = 128u - bit(i + 1);
        int least = popcount(ng[i] & low) + popcount(ng[i] & zero);
        for (U s = assigned;; s = (s - 1) & assigned) {
            least = max(least, demand[s | bit(i)] - total[s]);
            if (!s) break;
        }
        int spare = 2;
        for (U x = ng[i] & assigned; x; x &= x - 1) {
            int j = countr_zero(x);
            spare = min(spare, a[j] - popcount(ng[j] & low) - popcount(ng[j] & zero));
        }
        if (spare == 0) least = max(least, 4);
        if (spare == 1) least = max(least, 2);
        for (int v = least; v <= 12 - 2 * degrees[i]; ++v) {
            if (v == 1) continue;
            a[i] = v;
            int c = fees + deficits::basic(degrees[i], v);
            int h = hits + min(degrees[i], 2) * v;
            if (!i) {
                evaluate(total[assigned] + v, c, h);
            } else {
                for (U s = assigned;; s = (s - 1) & assigned) {
                    total[s | bit(i)] = total[s] + v;
                    if (!s) break;
                }
                assign(i - 1, low | (v < 4 ? bit(i) : 0u), zero | (!v ? bit(i) : 0u), c, h);
            }
        }
    }

    bool verify() {
        for (U s = 1; s < 128; ++s) {
            for (U x = s; x; x &= x - 1) demand[s] += popcount(ng[countr_zero(x)] & s);
            if (!demand[s] && popcount(s) == 4) return false;
        }
        int m = edges * (edges - 1) / 2;
        for (int d : degrees) m -= d * (d - 1) / 2;
        base = 16 * m - 78 * edges + 602;
        assign(6, 0, 0, 0, 0);
        return true;
    }
};

void run() {
    deficits::verify("../capacity/bound_shapes.txt", weighted, false);
    mates::totals.report();
    cuts::totals.report();
    cout << "Separate " << separate << ", four mixed " << four << endl;
    oriented::verify(true);
    oriented::exclude({{{1, 0}, {2, 4}, {2, 4}, {2, 8}, {3, 0}, {4, 4}, {4, 4}}}, 6, 30);

    U edge[7][7]{};
    int idx = 0, graphs = 0;
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < i; ++j) edge[i][j] = edge[j][i] = bit(idx++);
    vector<bool> seen(bit(21));
    for (U mask = 0; mask < bit(21); ++mask) {
        if (seen[mask]) continue;
        Point p;
        for (int i = 0; i < 7; ++i)
            for (int j = 0; j < i; ++j) {
                if (edge[i][j] & mask) {
                    ++p.degrees[i];
                    ++p.degrees[j];
                    ++p.edges;
                } else {
                    p.ng[i] |= bit(j);
                    p.ng[j] |= bit(i);
                }
            }
        if (!is_sorted(p.degrees, p.degrees + 7) || p.degrees[6] > 4) continue;
        array<int, 7> order{0, 1, 2, 3, 4, 5, 6};
        do {
            bool ok = true;
            for (int i = 0; i < 7; ++i)
                if (p.degrees[i] != p.degrees[order[i]]) ok = false;
            if (!ok) continue;
            U image = 0;
            for (int i = 0; i < 7; ++i)
                for (int j = 0; j < i; ++j)
                    if (mask & edge[i][j]) image |= edge[order[i]][order[j]];
            seen[image] = true;
        } while (next_permutation(order.begin(), order.end()));
        graphs += p.verify();
    }
    check(graphs == 454 && assignments > 0, "census");
    cout << graphs << " graphs, " << assignments << " assignments, " << lookups << " lookups, "
         << tight << " tight, minimum " << minimum << endl;
    static_assert(9 + 6 * 5 == 39 && 2 * 39 == 78 && 78 * (2079 - 1314) - 99 * 602 == 72);
    cout << "With no red line and the four-line theorem, 78(n - 1314) >= 72. Hence n >= 1317."
         << endl;
}
} // namespace capacity

int main() {
    try {
        capacity::run();
    } catch (const exception& ex) {
        cerr << ex.what() << endl;
        return 1;
    }
}
