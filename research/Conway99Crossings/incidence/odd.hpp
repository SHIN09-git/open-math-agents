// Additional line bounds in odd.md, called only after the usual deficit tests.
#pragma once

namespace odd {
using deficits::Test;

inline bool separation(const Test &q, int i) {
    // At i there must be two (1,1) pairs and two (0,2) pairs.
    int mixed = 0, active = 0;
    for (int j : q.ng[i]) {
        mixed += q.t[i][j] == 1 && q.t[j][i] == 1;
        active += q.t[i][j] == 0 && q.t[j][i] == 2;
    }
    if (mixed != 2 || active != 2) return false;

    // Look for k with two outgoing pairs ki,kj. Opposite vectors forbid
    // edges between X_ik and X_ij. At E_i = 0 such edges are mandatory.
    for (int k : q.ng[i]) {
        if (q.t[i][k] != 0) continue;
        int total = 0, hits = 0;
        bool pure = true;
        for (int j : q.ng[k]) {
            if (q.t[k][j] && q.t[j][k]) pure = false;
            if (q.t[k][j] == 2) {
                ++total;
                // t values off the current graph may be stale. Test membership first.
                if (find(q.ng[i].begin(), q.ng[i].end(), j) != q.ng[i].end())
                    hits += q.t[i][j] == 1;
            }
        }
        if (pure && total == 2 && hits == 1) return true;
    }
    return false;
}

inline void check_mixed(const Test &q) {
    // The two isolated lines see the same two mixed pairs. The other
    // two nongrid pairs match {2,3} with {4,5}.
    auto has = [&](int x, int y, int a, int b) {
        return find(q.ng[x].begin(), q.ng[x].end(), y) != q.ng[x].end() &&
               q.t[x][y] == a && q.t[y][x] == b;
    };
    check(has(1, 0, 2, 0), "mixed case: 01");
    for (int i : {0, 1}) {
        for (int j : {2, 3}) check(has(i, j, 1, 1), "mixed case: mixed pairs");
        for (int j : {4, 5, 6}) check(has(j, i, 2, 0), "mixed case: incoming");
    }
    check(q.pairs.size() == 13 &&
              ((has(4, 2, 2, 0) && has(5, 3, 2, 0)) ||
               (has(4, 3, 2, 0) && has(5, 2, 2, 0))),
          "mixed case: matching");
}

inline int refine(const Test &q) {
    int sum = 0;
    for (int i = 0; i < 7; ++i) {
        int bound = q.price(i);
        auto [d, a] = q.shape[i];
        if (a == 5) {
            int doubles = 0, links = 0;
            for (int j : q.ng[i]) {
                doubles += q.t[i][j] == 2 && !q.t[j][i];
                links += 2 - q.t[j][i];
            }
            if (doubles == 2 && links == 4) bound = max(bound, 5);
        }
        if (d == 2 && a == 2 && separation(q, i)) bound = max(bound, 2);
        sum += bound;
    }
    if (q.shape == deficits::Shape{{{0, 2}, {0, 4}, {3, 2}, {3, 2}, {3, 6}, {3, 6}, {4, 4}}}) {
        check_mixed(q);
        sum = max(sum, 4);
    }
    return sum;
}
} // namespace odd
