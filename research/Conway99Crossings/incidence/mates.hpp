// Four unused mate pairs and cancellation. See mates.md. Requires deficits.hpp and odd.hpp.
#pragma once

namespace mates {
using deficits::Test;
constexpr int impossible = 1000;  // The empty minimum in deficits::Test.
struct Counts {
    int clique = 0, cancel = 0, split = 0, kept = 0, raised = 0;
    void report() const {
        cout << "Additional tests: clique=" << clique << " cancel=" << cancel << " split=" << split
             << " kept=" << kept << " raised=" << raised << endl;
    }
};
inline Counts totals;

struct Relations {
    unsigned at[7]{}, mixed = 0, opposite[21]{}, orthogonal[21]{};
    int n;
    explicit Relations(const Test &q) : n(int(q.pairs.size())) {
        unsigned outgoing[7]{}, incoming[7]{};
        for (int e = 0; e < n; ++e) {
            auto [i, j] = q.pairs[e];
            unsigned bit = 1u << e;
            at[i] |= bit;
            at[j] |= bit;
            // Only read t on pairs present in the current graph.
            int x = q.t[i][j], y = q.t[j][i];
            if (x == 1 || y == 1) mixed |= bit;
            if (x + y != 2 || x == 1) continue;
            outgoing[x ? i : j] |= bit;
            incoming[x ? j : i] |= bit;
        }
        for (int i = 0; i < 7; ++i) {
            if ((outgoing[i] | incoming[i]) != at[i]) continue;
            for (unsigned side : {outgoing[i], incoming[i]}) {
                for (unsigned u = side; u; u &= u - 1) {
                    int e = countr_zero(u);
                    orthogonal[e] |= at[i] ^ side;
                    if (popcount(side) == 2) opposite[e] |= side ^ (1u << e);
                }
            }
        }
    }
    bool has_four() const {
        // A four-clique in D means all its missing pairs meet the other three labels.
        for (int i = 0; i < 7; ++i)
            for (int j = 0; j < i; ++j)
                for (int k = 0; k < j; ++k)
                    if (popcount(at[i] | at[j] | at[k]) == n) return true;
        return false;
    }
    bool matched(unsigned set) const {
        if (!set) return true;
        int first = countr_zero(set);
        set ^= 1u << first;
        for (unsigned u = set & opposite[first]; u; u &= u - 1)
            if (matched(set ^ (u & (0u - u)))) return true;
        return false;
    }
    bool contradiction(const Test &q) const {
        // Guess the surviving terms, then find a perfect matching on everything else.
        unsigned full = (1u << n) - 1;
        for (int e = 0; e < n; ++e) {
            auto [i, j] = q.pairs[e];
            unsigned set = full ^ (at[i] | at[j]);
            if (popcount(set) % 2) {
                for (unsigned u = set; u; u &= u - 1) {
                    unsigned target = u & (0u - u);
                    if ((mixed & (target | (1u << e))) && matched(set ^ target)) return true;
                }
                continue;
            }
            if (matched(set)) return true;
            if (q.t[i][j] + q.t[j][i] == 4) continue;
            for (unsigned u = set; u; u &= u - 1) {
                int f = countr_zero(u);
                for (unsigned v = u & orthogonal[f]; v; v &= v - 1)
                    if (matched(set ^ (1u << f) ^ (v & (0u - v)))) return true;
            }
        }
        return false;
    }
};

inline int refine(const Test &q) {
    Relations r(q);
    if (r.has_four()) {
        ++totals.clique;
        return impossible;
    }
    if (r.contradiction(q)) {
        ++totals.cancel;
        return impossible;
    }
    int sum = 0;
    for (int i = 0; i < 7; ++i) {
        int bound = q.price(i);
        auto [degree, inactive] = q.shape[i];
        if (degree == 2) {
            // Count links retained from the present fibre, with multiplicity.
            int kept = 0;
            bool both = false, forced = false;
            for (int k : q.ng[i]) {
                int links = 2 - q.t[k][i];
                kept += links;
                if (links == 2 && q.t[i][k] == 2) both = true;
                if (links || q.ng[k].size() != 2) continue;
                int j = q.ng[k][0] + q.ng[k][1] - i;
                if (find(q.ng[i].begin(), q.ng[i].end(), j) != q.ng[i].end() &&
                    q.t[j][i] == 1)
                    forced = true;
            }
            if (forced && kept > 2) {
                ++totals.split;
                return impossible;
            }
            if (kept == 2) {
                if (inactive == 3 && forced) bound = max(bound, 3);
                if (inactive == 4) bound = max(bound, 4);
                if (inactive == 5 && both) bound = max(bound, 7);
            }
        }
        sum += bound;
    }
    ++totals.kept;
    int old = odd::refine(q);
    totals.raised += sum > old;
    return max(old, sum);
}
} // namespace mates
