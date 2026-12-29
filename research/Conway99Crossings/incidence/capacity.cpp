// Independent integer checks for capacity.md, fibers.md, repeats.md and triads.md. Run from incidence/.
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
int separate = 0, four = 0, positive = 0, negative = 0, credits = 0;

int fiber_value(const Test& q) {
    int result = 0;
    for (int i = 0; i < 7; ++i) {
        if (q.shape[i] != pair{2, 4}) continue;
        int links[3]{};
        for (int j : q.ng[i])
            if (q.t[i][j] == 2) ++links[2 - q.t[j][i]];
        if (links[1])
            result -= 8;
        else if (links[2] == 1)
            result += 4;
    }
    positive += result > 0;
    negative += result < 0;
    return result;
}

int diagonal_credit(const Test& q) {
    int loss = 0, pairs = 0;
    U neighbors[7]{};
    for (int i = 0; i < 7; ++i) {
        neighbors[i] = 127u ^ bit(i);
        for (int j : q.ng[i]) neighbors[i] ^= bit(j);
    }
    for (const auto& [i, j] : q.pairs) {
        loss += q.t[i][j] + q.t[j][i] - 2;
        if (q.t[i][j] == 2 && q.t[j][i] == 2 && popcount(neighbors[i] & neighbors[j]) >= 2) ++pairs;
    }
    check(loss >= 2 * pairs, "diagonal budget");
    credits += loss > 2 * pairs;
    return loss - 2 * pairs;
}

#include "triads.hpp"

template <int goal> int weighted(const Test& q) {
    constexpr bool fibers = goal >= 1320;
    constexpr int u = goal == 1323 ? 19 : fibers ? 12 : 5;
    constexpr int v = goal == 1323 ? 4 : fibers ? 5 : 2;
    int e = cuts::refine(q);
    if (e == mates::impossible) return inf;
    if (q.shape == Shape{{{0, 0}, {0, 4}, {2, 4}, {2, 4}, {2, 8}, {4, 4}, {4, 4}}} ||
        q.shape == Shape{{{0, 0}, {0, 4}, {2, 4}, {2, 4}, {3, 6}, {3, 6}, {4, 4}}})
        e = max(e, 6);
    if (q.shape == Shape{{{0, 0}, {1, 4}, {1, 4}, {2, 4}, {2, 8}, {4, 4}, {4, 4}}}) e = max(e, 8);

    if (fibers && q.shape == Shape{{{0, 0}, {1, 4}, {1, 4}, {2, 4}, {3, 6}, {3, 6}, {4, 4}}})
        e = max(e, 8);
    if constexpr (goal == 1326) return triads::score(q, e);
    bool extra = goal == 1323;
    for (auto [d, a] : q.shape)
        if (d == 2 && a > 4) extra = false;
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
                    for (U side : {left, right}) {
                        bool single = popcount(side & mask) == 1;
                        price += single || (fibers && popcount(side & ~mask) == 1);
                        price += extra && single;
                    }
                best = min(best, price);
                if (!force || popcount(sub) == 1) conditional = min(conditional, price);
            }
            if (!sub) break;
        }
        if (best == inf) return inf;
        s += best;
        z += conditional;
    }
    int bonus = fibers ? fiber_value(q) : 0;
    if (goal == 1323) bonus += 8 * diagonal_credit(q);
    if (!e) {
        separate += z > s;
        return bonus + min(v * z, 2 * u + v * s);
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
        return bonus + min(u * 6 + v * 8, u * 8 + v * 4);
    }
    return bonus + u * e + v * s;
}

I assignments = 0, lookups = 0, tight = 0;
int minimum = inf;

// No cost-based pruning. Generate the a's in descending order of grid degree.
template <int goal> struct Point {
    int degrees[7]{}, a[7]{}, demand[128]{}, total[128]{}, edges = 0, base = 0, star = 0;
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
        const int s = singles(0) + singles(1);
        int margin, k;
        if constexpr (goal >= 1320) {
            int marked = 0, chosen = 0, over = 0;
            for (int i = 0; i < 7; ++i) {
                marked += degrees[i] == 0 && a[i] == 3;
                chosen += degrees[i] == 2 && a[i] == 4;
                if (degrees[i] == 2) over += max(0, a[i] - 4);
            }
            const int h = marked - 3 * min(marked, excess);
            if constexpr (goal == 1326) {
                margin = base + 30 * excess - 16 * hits + 8 * over;
                k = 20 * max(fees, 2 * excess) + (over ? 4 : 7) * s -
                    22 * min(chosen, excess) - 2 * star;
            } else if constexpr (goal == 1323) {
                margin = base + 33 * excess - 16 * hits + 8 * over + 6 * h;
                k = 19 * max(fees, 2 * excess) + (over ? 4 : 8) * s - 8 * min(chosen, excess);
            } else {
                margin = base + 26 * excess - 10 * hits + h;
                k = 12 * max(fees, 2 * excess) + 5 * s - 8 * min(chosen, excess);
            }
        } else {
            margin = base + 9 * excess - 4 * hits;
            k = 5 * max(fees, 2 * excess) + 2 * s;
        }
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
        if constexpr (goal == 1326) {
            base = 64 * m - 316 * edges + 2413;
            for (int i = 0; i < 7; ++i)
                for (int j = 0; j < i; ++j)
                    star += !(ng[i] & bit(j)) && degrees[i] + degrees[j] == edges + 1;
        } else if constexpr (goal == 1323)
            base = 64 * m - 310 * edges + 2376;
        else if constexpr (goal == 1320)
            base = 40 * m - 196 * edges + 1508;
        else
            base = 16 * m - 78 * edges + 602;
        assign(6, 0, 0, 0, 0);
        return true;
    }
};

template <int goal> void run() {
    static_assert(goal == 1317 || goal == 1320 || goal == 1323 || goal == 1326);
    const auto table = goal == 1326   ? "../triads/bound_shapes.txt"
                       : goal == 1323 ? "../repeats/bound_shapes.txt"
                       : goal == 1320 ? "../fibers/bound_shapes.txt"
                                      : "../capacity/bound_shapes.txt";
    deficits::verify(table, weighted<goal>, false);
    mates::totals.report();
    cuts::totals.report();
    cout << "Separate " << separate << ", four mixed " << four << endl;
    if (goal == 1326) {
        check(triads::triangles == 12 && triads::directed == 6 && deficits::surplus.size() == 838,
              "additional cases");
        cout << "Triangle cuts " << triads::triangles << ", signed products " << triads::directed
             << endl;
    }
    if (goal >= 1323) cout << "Diagonal credit " << credits << endl;
    if (goal >= 1320) cout << "Positive " << positive << ", negative " << negative << endl;
    oriented::verify(true);
    oriented::exclude({{{1, 0}, {2, 4}, {2, 4}, {2, 8}, {3, 0}, {4, 4}, {4, 4}}}, 6, 30);

    U edge[7][7]{};
    int idx = 0, graphs = 0;
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < i; ++j) edge[i][j] = edge[j][i] = bit(idx++);
    vector<bool> seen(bit(21));
    for (U mask = 0; mask < bit(21); ++mask) {
        if (seen[mask]) continue;
        Point<goal> p;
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
    if constexpr (goal == 1326) {
        static_assert(2 * (30 + 8 + 6 * 20) == 316 && 316 * (2079 - 1323) - 99 * 2413 == 9);
        cout << "With no red line and the four-line theorem, 316(n - 1323) >= 9. Hence n >= 1326."
             << endl;
        return;
    }
    if constexpr (goal == 1323) {
        static_assert(33 + 6 * 19 + 8 == 155 && 2 * 155 == 310 &&
                      310 * (2079 - 1320) - 99 * 2376 == 66);
        cout << "With no red line and the four-line theorem, 310(n - 1320) >= 66. Hence n >= 1323."
             << endl;
        return;
    }
    if constexpr (goal == 1320) {
        static_assert(26 + 6 * 12 == 98 && 2 * 98 == 196 && 196 * (2079 - 1317) - 99 * 1508 == 60);
        cout << "With no red line and the four-line theorem, 196(n - 1317) >= 60. Hence n >= 1320."
             << endl;
        return;
    }
    static_assert(9 + 6 * 5 == 39 && 2 * 39 == 78 && 78 * (2079 - 1314) - 99 * 602 == 72);
    cout << "With no red line and the four-line theorem, 78(n - 1314) >= 72. Hence n >= 1317."
         << endl;
}
} // namespace capacity

int main(int argc, char** argv) {
    try {
        if (argc == 1)
            capacity::run<1317>();
        else if (argc == 2 && string(argv[1]) == "--fibers")
            capacity::run<1320>();
        else if (argc == 2 && string(argv[1]) == "--repeats")
            capacity::run<1323>();
        else if (argc == 2 && string(argv[1]) == "--triads")
            capacity::run<1326>();
        else
            throw runtime_error("usage: capacity [--fibers | --repeats | --triads]");
    } catch (const exception& ex) {
        cerr << ex.what() << endl;
        return 1;
    }
}
