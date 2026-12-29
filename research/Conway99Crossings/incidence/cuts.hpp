// The two cut identities and local matching tests in cuts.md.
#pragma once

namespace cuts {
using deficits::Shape;
using deficits::Test;

struct Counts {
    int norm = 0, product = 0, last = 0, cut = 0;
    void report() const {
        cout << "Corner tests: norm=" << norm << " product=" << product << " last=" << last
             << " cut=" << cut << endl;
    }
};
inline Counts totals;

bool conflict(const Test &q) {
    mates::Relations r(q);
    unsigned directed[7][2]{};
    for (int i = 0; i < 7; ++i) {
        auto &side = directed[i];
        int other = 0, sum = 0;
        for (int j : q.ng[i]) {
            int x = q.t[i][j], y = q.t[j][i];
            if (x + y == 2 && x != 1)
                side[x / 2] |= 1u << q.index[i][j];
            else {
                ++other;
                sum = x + y;
            }
        }
        if (other == 1 && sum == 3 && (has_single_bit(side[0]) || has_single_bit(side[1]))) {
            ++totals.norm;
            return true;
        }
    }
    // In a directed triple, two terms with opposite partners cannot
    // have orthogonal partners.
    for (int i = 0; i < 7; ++i) {
        const auto &side = directed[i];
        if ((side[0] | side[1]) != r.at[i]) continue;
        for (unsigned group : side) {
            if (popcount(group) != 3) continue;
            for (unsigned x = group; x; x &= x - 1) {
                int e = countr_zero(x);
                for (unsigned y = x & (x - 1); y; y &= y - 1) {
                    int f = countr_zero(y);
                    for (unsigned z = r.opposite[e]; z; z &= z - 1) {
                        if (r.orthogonal[countr_zero(z)] & r.opposite[f]) {
                            ++totals.product;
                            return true;
                        }
                    }
                }
            }
        }
    }
    return false;
}

// Compare all edges, including both deficits, using explicit permutations.
bool matches(const Test &q, const vector<int> &codes, bool swap23) {
    if (codes.size() != q.pairs.size()) return false;
    auto label = [=](int x) { return swap23 && (x == 2 || x == 3) ? 5 - x : x; };
    for (int code : codes) {
        int i = label(code / 1000), j = label(code / 100 % 10);
        if (find(q.ng[i].begin(), q.ng[i].end(), j) == q.ng[i].end() ||
            10 * q.t[i][j] + q.t[j][i] != code % 100)
            return false;
    }
    return true;
}

int cut_bound(const Test &q) {
    if (q.shape == Shape{{{0, 2}, {0, 3}, {2, 3}, {2, 6}, {2, 8}, {4, 4}, {4, 4}}}) {
        check(matches(q, {111, 211, 302, 402, 502, 602, 1211, 1312, 1402, 1502, 1602,
                          2312, 2402, 3402}, false), "uncovered first cut table");
        return 8;
    }
    if (q.shape == Shape{{{0, 2}, {1, 2}, {2, 6}, {2, 6}, {3, 2}, {4, 4}, {4, 4}}}) {
        const vector<int> codes{111, 202, 302, 411, 502, 602, 1202, 1311, 1502, 1602,
                                2311, 2411, 3420};
        check(matches(q, codes, false) || matches(q, codes, true), "uncovered second cut table");
        return 6;
    }
    return 0;
}

int refine(const Test &q) {
    int old = mates::refine(q);
    if (old == mates::impossible || conflict(q)) return mates::impossible;
    int sum = 0;
    for (int i = 0; i < 7; ++i) {
        int links = 0;
        for (int j : q.ng[i]) links += 2 - q.t[j][i];
        // If equality requires exactly r-1 links in the last matching,
        // parity improves the lower bound by two.
        int base = q.price(i);
        int forbidden = 3 * q.shape[i].second - 2 * (links + int(q.ng[i].size()) - 1);
        sum += base + 2 * (base == forbidden);
    }
    totals.last += sum > old;
    int bound = max(old, sum);
    int cut = cut_bound(q);
    totals.cut += cut > bound;
    return max(bound, cut);
}
} // namespace cuts
