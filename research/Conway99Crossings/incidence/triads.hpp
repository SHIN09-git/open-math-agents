// Additional local inequalities in triads.md. Included in namespace capacity.
#pragma once

namespace triads {
inline int directed = 0, triangles = 0;
using Labels = array<int, 7>;

// Match the entire table, including the direction of both deficits.
// Only permute labels carrying the same (d,a).
bool matches(const Test& q, const vector<int>& words) {
    if (words.size() != q.pairs.size()) return false;
    Labels p{0, 1, 2, 3, 4, 5, 6};
    do {
        bool ok = true;
        for (int i = 0; i < 7; ++i) ok &= q.shape[p[i]] == q.shape[i];
        if (!ok) continue;
        for (int w : words) {
            int i = p[w / 1000], j = p[w / 100 % 10];
            if (find(q.ng[i].begin(), q.ng[i].end(), j) == q.ng[i].end() ||
                10 * q.t[i][j] + q.t[j][i] != w % 100) {
                ok = false;
                break;
            }
        }
        if (ok) return true;
    } while (next_permutation(p.begin(), p.end()));
    return false;
}

int cut(const Test& q) {
    if (q.shape == Shape{{{0, 2}, {0, 2}, {2, 4}, {2, 6}, {2, 8}, {4, 4}, {4, 4}}} &&
        matches(q, {111, 211, 302, 402, 502, 602, 1211, 1302, 1402, 1502, 1602, 2322, 2402, 3402}))
        return 8;
    if (q.shape == Shape{{{0, 2}, {0, 2}, {2, 6}, {2, 6}, {2, 6}, {4, 4}, {4, 4}}} &&
        matches(q, {111, 202, 302, 411, 502, 602, 1202, 1302, 1411, 1502, 1602, 2322, 2402, 3402}))
        return inf;
    if (q.shape == Shape{{{0, 2}, {2, 2}, {2, 4}, {2, 6}, {4, 4}, {4, 4}, {4, 4}}} &&
        matches(q, {111, 211, 302, 402, 502, 602, 1211, 1302, 1402, 2322, 2502, 3602}))
        return 8;
    if (q.shape == Shape{{{0, 3}, {1, 2}, {2, 3}, {2, 8}, {3, 2}, {4, 4}, {4, 4}}} &&
        matches(q, {111, 211, 302, 411, 502, 602, 1211, 1302, 1502, 1602, 2302, 2411, 3420}))
        return 4;
    if (q.shape == Shape{{{0, 3}, {1, 2}, {2, 4}, {2, 8}, {3, 2}, {4, 4}, {4, 4}}} &&
        matches(q, {111, 212, 302, 411, 502, 602, 1211, 1302, 1502, 1602, 2302, 2411, 3420}))
        return 5;
    return 0;
}

// Test a signed sum of products, without constructing a Gram matrix.
bool refutes(const Test& q, const vector<int>& names, const vector<array<int, 3>>& terms,
             int expected, int gap) {
    vector<int> words;
    vector<oriented::Arc> arcs;
    for (int n : names) {
        int a = n / 10, b = n % 10;
        arcs.emplace_back(a, b);
        words.push_back(1000 * a + 100 * b + 20);
    }
    if (!matches(q, words)) return false;
    oriented::Test test(arcs);
    int count = 0, sum = 0;
    for (int a = 0; a < 7; ++a)
        for (int b = a + 1; b < 7; ++b) {
            int own;
            auto rows = test.enumerate(a, b, own);
            check(!rows.empty(), "empty corner group");
            int best = inf;
            for (const auto& r : rows) {
                int value = 0;
                for (auto [i, j, c] : terms) value += c * (r.at(i) - 7 * (i == own)) * r.at(j);
                best = min(best, value);
                ++count;
            }
            sum += best;
        }
    check(count == expected && sum == gap && sum > 0, "signed product inequality");
    return true;
}

int score(const Test& q, int e) {
    if (q.shape == Shape{{{1, 0}, {1, 4}, {2, 4}, {3, 6}, {3, 6}, {4, 0}, {4, 4}}}) {
        check(refutes(q, {10, 20, 30, 40, 60, 21, 31, 41, 15, 32, 62, 45},
                      {{3, 3, 1}, {7, 3, 1}}, 83, 2) ||
                  refutes(q, {10, 20, 30, 40, 60, 12, 31, 41, 61, 32, 25, 45},
                          {{2, 2, 1}, {6, 2, 1}}, 81, 2) ||
                  refutes(q, {10, 20, 30, 40, 60, 21, 31, 15, 61, 32, 42, 45},
                          {{0, 0, -1}, {0, 1, 1}, {0, 9, -1}, {2, 0, 1}, {4, 0, 1},
                           {7, 9, 1}, {9, 0, -1}, {10, 0, 1}, {11, 9, -1}}, 80, 1),
              "uncovered orientation");
        ++directed;
        return inf;
    }
    int b = cut(q);
    triangles += b > 0;
    if (b == inf) return inf;
    e = max(e, b);

    U low[2]{}, marked = 0, two = 0, nb[7]{};
    for (int i = 0; i < 7; ++i) {
        auto [d, a] = q.shape[i];
        for (int h = 0; h < 2; ++h)
            if (d <= h) low[h] |= bit(i);
        if (d == 2 && a > 4) marked |= bit(i);
        if (a == 2) two |= bit(i);
        for (int j : q.ng[i]) nb[i] |= bit(j);
    }
    int s = 0, z = 0;
    for (int i = 0; i < 7; ++i) {
        U both = 0, once = 0;
        bool mixed = true;
        for (int j : q.ng[i]) {
            if (q.t[j][i] == 2) both |= bit(j);
            if (q.t[j][i] == 1) {
                once |= bit(j);
                mixed &= q.t[i][j] == 1;
            }
        }
        bool force = (two & bit(i)) && popcount(once) == 2 && mixed;
        int best = inf, conditional = inf;
        for (U sub = once;; sub = (sub - 1) & once) {
            U left = both | sub, right = both | (once ^ sub);
            if (popcount(left) != 1 && popcount(right) != 1) {
                int value = 0;
                for (U side : {left, right})
                    for (int h = 0; h < 2; ++h) {
                        bool single = popcount(side & low[h]) == 1;
                        if (single || popcount(side & ~low[h]) == 1) value += 4;
                        if (single && !(side & marked)) value += 3 + h;
                    }
                best = min(best, value);
                if (!force || popcount(sub) == 1) conditional = min(conditional, value);
            }
            if (!sub) break;
        }
        if (best == inf) return inf;
        s += best;
        z += conditional;
    }
    int value = 20 * e + s;
    if (!e) {
        int j = 0;
        for (U t = two; t; t = (t - 1) & two) {
            if (popcount(t) != 3) continue;
            bool clique = true;
            for (U u = t; u; u &= u - 1) clique &= popcount(nb[countr_zero(u)] & t) == 2;
            if (clique) j = max(j, popcount(t & ~low[0]));
        }
        separate += z > s;
        value = min(z + 2 * j, 40 + s);
    }
    if (q.shape == Shape{{{0, 2}, {0, 2}, {2, 4}, {2, 6}, {2, 6}, {4, 4}, {4, 4}}} && e < 8) {
        check(e == 6 && s == 16 &&
                  cuts::matches(q, {111, 211, 302, 402, 502, 602, 1211, 1302, 1402, 1502,
                                    1602, 2311, 2411, 3411}, false),
              "four mixed pairs");
        ++four;
        value = min(120 + 32, 160 + s);
    }
    int grid = 0;
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < i; ++j) {
            if (nb[i] & bit(j)) continue;
            int k = 22 - int(q.pairs.size()) - q.shape[i].first - q.shape[j].first;
            check(k >= 0, "crossing count");
            bool x = !q.shape[i].second, y = !q.shape[j].second;
            if (!k) grid -= 1 + (x || y);
            else if (x && y) grid += 4;
        }
    return value + 11 * (fiber_value(q) / 4) + 8 * diagonal_credit(q) + grid;
}
} // namespace triads
