// Independent verification. Use ./audit for the incidence certificates and
// ./audit --ruling, --patch, --cycle, --interval, --separation, --products,
// --deficits, --four, --red-free, --oriented, --odd, --mates, --cuts or --bridges.
// Compile with g++ -O3 -std=c++20 audit.cpp -o audit, then run ./audit in this directory.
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
using I = int64_t;
using U = unsigned;
constexpr int degree[8] = {0, 1, 2, 3, 4, 1, 6, 2};
constexpr int lo[8] = {0, 2, 0, 0, 0, 0, 0, 5};
constexpr int hi[8] = {12, 10, 4, 6, 4, 0, 0, 8};
constexpr I none = numeric_limits<I>::max() / 4;

void check(bool ok, const string &why) {
    if (!ok)
        throw runtime_error(why);
}
#include "resolution.hpp"
#include "deficits.hpp"
#include "oriented.hpp"
#include "odd.hpp"
#include "mates.hpp"
#include "cuts.hpp"

I read_value(istream &file) {
    I x = 0;
    check(bool(file >> x) && -2000000000LL <= x && x <= 2000000000LL, "invalid coefficient");
    return x;
}
void finish(istream &file) {
    file >> ws;
    check(file.eof(), "unconsumed table data");
}

struct Cert {
    int g;
    bool use_clique;
    string title;
    I alpha, beta, b, eta, tau, gamma = 0, mu = 0, bonus[5]{}, u[8]{}, f[8][8]{};
    I transfer = 0, odd_weight = 0, split_weight = 0;
    bool limit_marks = false;
    I weight[8][8][11][3];
    using Prices = array<array<array<I, 8>, 8>, 2>;
    map<string, Prices> prices;
    struct AxisPrices {
        I rho[2][8]{}, xi[2][8]{};
    };
    map<string, AxisPrices> axes;
    I point_min = none, grid_min = none;

    explicit Cert(int target, bool clique = false, const string &folder = "",
                  const string &side = "")
        : g(target), use_clique(clique) {
        title = g ? to_string(g) : (!folder.empty() ? "bound" : (clique ? "clique" : "bound"));
        if (!side.empty())
            title = side;
        const string prefix = (g                ? string()
                               : folder.empty() ? "../ruling/"
                                                : "../" + folder + "/") +
                              title + "_";
        ifstream cf(prefix + "coefficients.txt");
        if (g)
            check(read_value(cf) == g, "wrong target");
        for (auto ptr : {&alpha, &beta, &b, &eta, &tau})
            *ptr = read_value(cf);
        if (g)
            gamma = read_value(cf);
        else {
            mu = read_value(cf);
            check(mu > 0, "ruling multiplier");
        }
        check(b >= 0 && eta >= 0 && tau >= 0 && gamma >= 0, "negative multiplier");
        for (int i = 1; i <= 4; i++)
            bonus[i] = read_value(cf);
        for (int i = 1; i <= 7; i++) {
            u[i] = read_value(cf);
            check(u[i] >= 0, "negative hit price");
        }
        for (int i = 1; i <= 7; i++)
            for (int j = 1; j <= 7; j++)
                f[i][j] = read_value(cf);
        finish(cf);
        if (!side.empty()) {
            ifstream rate(prefix + "rate.txt");
            transfer = read_value(rate);
            finish(rate);
            check(transfer >= 0 && transfer <= 2 * tau, "contraction multiplier");
        }
        limit_marks = folder == "cuts" || folder == "bridges";
        if (folder == "bridges") {
            ifstream split(prefix + "split.txt");
            split_weight = read_value(split);
            finish(split);
            check(0 <= split_weight && split_weight <= b, "low-degree mixed pair");
            for (int label : {2, 3, 4, 7})
                check(2 * split_weight <= b + u[label], "mixed pair capacity");
            for (I price : bonus)
                check(price == 0, "duplicate unused side allowance");
        }
        if (folder == "odd" || folder == "mates" || limit_marks) {
            ifstream mark(prefix + "mark.txt");
            odd_weight = read_value(mark);
            finish(mark);
            check(odd_weight >= 0, "negative mark weight");
        }
        for (int i = 1; i <= 4; i++) {
            I spare = i == 4 ? 4 * b : 2 * b + min(i, 2) * u[i];
            check(0 <= bonus[i] && bonus[i] <= min(2 * tau, spare), "invalid bonus");
        }
        for (auto &a : weight)
            for (auto &d : a)
                for (auto &k : d)
                    fill_n(k, 3, none);
        ifstream cells(prefix + "cells.txt");
        int i, j, k, r, entries = 0;
        while (cells >> ws && cells.peek() != EOF) {
            check(bool(cells >> i >> j >> k >> r) && 1 <= i && i <= j && j <= 7 && 0 <= k &&
                      k <= 10 && 0 <= r && r <= 2,
                  "invalid cell key");
            check(weight[i][j][k][r] == none, "repeated cell key");
            weight[i][j][k][r] = weight[j][i][k][r] = read_value(cells);
            entries++;
        }
        finish(cells);
        check(entries == 350, "unexpected number of cell types");
        ifstream tf(prefix + "tips.txt");
        check(bool(tf), "missing tips");
        string row;
        while (getline(tf, row)) {
            istringstream ln(row);
            string a, c, t;
            check(bool(ln >> a >> c) && a.size() == 3 && c.size() == 3 && a <= c &&
                      is_sorted(a.begin(), a.end()) && is_sorted(c.begin(), c.end()) &&
                      (a + c).find_first_not_of("1234567") == string::npos,
                  "grid code");
            auto &ps = prices[a + c];
            while (ln >> t) {
                check(t.size() >= 5 && t[3] == '=' && (t[0] == '0' || t[0] == '1'), "bad tip");
                int side = t[0] - '0';
                check((side ? c : a).find(t[1]) != string::npos &&
                          (side ? a : c).find(t[2]) != string::npos,
                      "wrong tip labels");
                I &rate = ps[side][t[1] - '0'][t[2] - '0'];
                istringstream rn(t.substr(4));
                check(!rate, "duplicate tip");
                rate = read_value(rn);
                finish(rn);
                check(rate > 0, "nonpositive price");
            }
        }
        if (!folder.empty()) {
            ifstream af(prefix + "axes.txt");
            check(bool(af), "missing axes");
            while (getline(af, row)) {
                istringstream ln(row);
                string a, c, t;
                check(bool(ln >> a >> c) && a.size() == 3 && c.size() == 3 && a <= c &&
                          is_sorted(a.begin(), a.end()) && is_sorted(c.begin(), c.end()) &&
                          (a + c).find_first_not_of("1234567") == string::npos,
                      "axis grid");
                auto &ax = axes[a + c];
                while (ln >> t) {
                    check(t.size() >= 5 && t[3] == '=' && (t[0] == 'r' || t[0] == 'x') &&
                              (t[1] == '0' || t[1] == '1'),
                          "axis key");
                    int s = t[1] - '0', d = t[2] - '0';
                    check((s ? c : a).find(t[2]) != string::npos, "axis label");
                    I &val = t[0] == 'r' ? ax.rho[s][d] : ax.xi[s][d];
                    check(!val, "duplicate axis price");
                    istringstream rn(t.substr(4));
                    val = read_value(rn);
                    finish(rn);
                    check(val > 0, "nonpositive axis price");
                }
            }
        }
    }

    // Check every template against every recorded cell type. No point code
    // is used to decide which cell types to try in the grid check.
    void grids() {
        vector<string> list;
        for (char i = '1'; i <= '7'; i++)
            for (char j = i; j <= '7'; j++)
                for (char k = j; k <= '7'; k++)
                    list.push_back(string{i, j, k});
        int count = 0;
        for (const auto &a : list)
            for (const auto &c : list)
                if (a <= c) {
                    const string key = a + c;
                    const auto &rate = prices[key];
                    const auto &ax = axes[key];
                    int red = int(std::count(key.begin(), key.end(), '6'));
                    I slack = 0;
                    bool forced[2] = {}, possible = true;
                    if (mu) {
                        for (int s = 0; s < 2; s++) {
                            int zeros = 0, reds = 0, low = 0;
                            for (int l = 3 * s; l < 3 * s + 3; l++) {
                                const int d = key[l] - '0';
                                zeros += hi[d] == 0;
                                reds += d == 6;
                                low += lo[d];
                            }
                            if (zeros >= 2) {
                                forced[s] = true;
                                if (low > 0)
                                    possible = false;
                                slack += 9 * mu * reds;
                            }
                        }
                        if (!possible)
                            continue;
                    }
                    for (int l = 0; l < 6; l++) {
                        if (forced[l / 3])
                            continue;
                        int d = key[l] - '0', s = l / 3;
                        I h = 0;
                        for (int m = 3 * (1 - s); m < 3 * (2 - s); m++) {
                            int t = key[m] - '0';
                            h += rate[s][d][t] - f[d][t];
                        }
                        for (int m = 3 * s; m < 3 * s + 3; m++) {
                            int t = key[m] - '0';
                            h += ax.rho[s][t] + (m == l ? -1 : 2) * ax.xi[s][t];
                        }
                        slack -= h * (h >= 0 ? hi[d] : lo[d]);
                    }
                    for (int x = 0; x < 3; x++)
                        for (int y = 3; y < 6; y++) {
                            int i = key[x] - '0', j = key[y] - '0';
                            int off = red - (i == 6) - (j == 6);
                            I best = none;
                            for (int r = 0; r <= 2; r++)
                                for (int k = 0; k <= 10; k++) {
                                    I w = weight[i][j][k][r];
                                    if (w == none)
                                        continue;
                                    int e = k + degree[i] + degree[j] - 1;
                                    int t = r == 1 ? 2 * (i == 6 || j == 6) : 1;
                                    for (int endpoint : {x, y}) {
                                        int s = endpoint / 3, tip = endpoint == x ? j : i;
                                        bool can = true;
                                        I val = gamma * off * e - w +
                                                2 * k * ax.xi[s][key[endpoint] - '0'];
                                        for (int m = 3 * s; m < 3 * s + 3; m++)
                                            if (m != endpoint) {
                                                int d = key[m] - '0';
                                                if (k && hi[d] == 0)
                                                    can = false;
                                                val += k * (u[d] + rate[s][d][tip] + ax.rho[s][d] +
                                                            (degree[d] == 1) * b * t);
                                            }
                                        if (can)
                                            best = min(best, val);
                                    }
                                }
                            check(best != none, "empty cell");
                            slack += best;
                        }
                    check(slack > 0, "grid inequality at " + key);
                    grid_min = min(grid_min, slack);
                    count++;
                }
        check(count == (mu ? 3081 : 3570), "grid template count");
        cout << title << " grids: " << count << " templates, exact minimum margin " << grid_min
             << endl;
    }
};

vector<Cert> certs;
bool cycles = false;
bool at_bound = false;
bool separation = false;
bool products = false;
bool use_deficits = false;
bool four_free = false, red_free = false;
int omitted = 0, omitted_red = 0, omitted_dense = 0;
constexpr U bit(int i) { return 1u << i; }
int edge_id[7][7]{};
int graphs = 0, ordered = 0;
I assignments = 0;
struct AxisGraph {
    U miss[7]{}, restricted[7]{}, even = 0;
    int d[7]{}, label[7]{}, a[7]{}, active[7]{};
    int need[128]{}, total[128]{};
    int e = 0, m = 0, red = 0;
    struct Terms {
        I fixed = 0, coefficient[7]{};
    } cache[128][2];
    bool seen[128]{};
    int cost[7][13]{};

    void prepare(U tag) {
        for (size_t t = 0; t < certs.size(); t++) {
            const Cert &p = certs[t];
            Terms &z = cache[tag][t];
            z.fixed = 4 * p.b * m - p.alpha * e - p.beta - (p.gamma * (p.g + e) + 3 * p.mu) * red;
            for (int i = 0; i < 7; i++) {
                int s = label[i];
                z.coefficient[i] = -(2 * p.b * (d[i] > 0) + min(d[i], 2) * p.u[s]);
                for (int j = 0; j < 7; j++)
                    if (i != j && !(miss[i] & bit(j))) {
                        z.coefficient[i] -= p.f[s][label[j]];
                        if (i < j) {
                            int k = e + 1 - d[i] - d[j];
                            check(0 <= k && k <= 10, "crossing count");
                            I w = p.weight[s][label[j]][k][min(red, 2)];
                            check(w != none, "unlisted cell type");
                            z.fixed += w;
                        }
                    }
            }
        }
        seen[tag] = true;
    }

    int additional(U small, U exempt) const {
        // Return -1 if we can charge two units of unused excess.
        // Otherwise return a bit mask of all available triple types.
        U present = exempt;
        for (int i = 0; i < 7; i++)
            if (a[i] > 0 && active[i] > 0 && (a[i] != 4 || d[i] <= 1))
                present |= bit(i);
        int required[7]{};
        for (U x = small; x; x &= x - 1) {
            U y = present & miss[countr_zero(x)];
            if (popcount(y) == 2)
                for (; y; y &= y - 1)
                    required[countr_zero(y)]++;
        }
        for (int i = 0; i < 7; i++)
            if (required[i] > 0 && !(exempt & bit(i)) && required[i] + 2 > active[i])
                return -1;
        bool changed;
        do {
            changed = false;
            for (int i = 0; i < 7; i++)
                if (((present & ~exempt) & bit(i)) &&
                    popcount(miss[i] & present) < (a[i] == 4 ? 4 : 2)) {
                    present ^= bit(i);
                    changed = true;
                }
        } while (changed);
        if (small & ~present)
            return -1;
        int types = 0;
        for (U x = small; x; x &= x - 1) {
            int i = countr_zero(x);
            for (U y = (x & (x - 1)) & miss[i]; y; y &= y - 1) {
                int j = countr_zero(y);
                for (U z = (y & (y - 1)) & miss[j]; z; z &= z - 1) {
                    int k = countr_zero(z);
                    int n = (d[i] > 0) + (d[j] > 0) + (d[k] > 0);
                    if (n)
                        types |= bit(n == 1 ? d[i] + d[j] + d[k] : 4);
                }
            }
        }
        return types;
    }

    // Mark every superset of a forbidden triple of lines with a = 2.
    bool rejected[128]{};
    U mixed[7]{};
    void prepare_triples() {
        for (int i = 0; i < 7; i++)
            mixed[i] = miss[i] & ~restricted[i];
        for (U x = 1; x < 128; x++) {
            if (popcount(x) != 3)
                continue;
            bool triple = true, invalid = false;
            for (int j = 0; j < 7; j++)
                if (x & bit(j)) {
                    if (popcount(miss[j] & x) != 2)
                        triple = false;
                    if (d[j] > 2)
                        invalid = true;
                }
            if (!triple)
                continue;
            int outside_misses = 0;
            for (int j = 0; j < 7; j++)
                if (!(x & bit(j)))
                    outside_misses += popcount(miss[j] & ~x);
            if (outside_misses < 4)
                invalid = true;
            if (invalid)
                for (U t = x; t < 128; t++)
                    if ((t & x) == x)
                        rejected[t] = true;
        }
    }
    bool fails(U required, U positive, U small, U type34) const {
        U pool = positive;
        for (int i = 0; i < 7; i++)
            if (a[i] && active[i] && (a[i] != 4 || d[i] <= 1))
                pool |= bit(i);
        int cnt[7]{};
        for (U t = required; t; t &= t - 1) {
            U opt = mixed[countr_zero(t)] & pool;
            if (popcount(opt) == 2)
                for (; opt; opt &= opt - 1)
                    cnt[countr_zero(opt)]++;
        }
        for (int i = 0; i < 7; i++)
            if (cnt[i] && !(positive & bit(i)) && cnt[i] + 2 > active[i])
                return true;
        for (;;) {
            U old = pool;
            for (U t = pool & (~positive | required); t; t &= t - 1) {
                int i = countr_zero(t);
                if (popcount(mixed[i] & pool) < ((a[i] == 4 && !(positive & bit(i))) ? 4 : 2))
                    pool ^= bit(i);
            }
            if (required & ~pool)
                return true;
            if (old == pool)
                break;
        }
        for (U t = type34; t; t &= t - 1) {
            U cand = mixed[countr_zero(t)] & pool;
            for (U x = cand & small; x; x &= x - 1) {
                int i = countr_zero(x);
                for (U y = (x & (x - 1)) & miss[i]; y; y &= y - 1) {
                    int j = countr_zero(y);
                    if (popcount(cand) == 2 ||
                        (popcount(mixed[i] & pool) == 2 && popcount(mixed[j] & pool) == 2))
                        return true;
                }
            }
        }
        return false;
    }
    int cycle_gain(U small, U positive, int diff, U type34, U two_active) const {
        if (d[0] == 0 && d[1] == 2 && d[3] == 2 && d[4] == 4 && d[6] == 4 && a[0] == 0 &&
            all_of(a + 1, a + 7, [](int x) { return x == 4; }))
            return 6;
        // Sections 4 and 6 cover either grid neighbor of the degree-one line.
        if (d[0] == 0 && d[1] == 1 && d[2] == 2 && d[3] == 2 && d[4] == 3 && d[5] == 4 &&
            d[6] == 4 && a[0] == 0 && a[1] == 4 && a[2] == 4 && a[3] == 4 && a[4] == 6 &&
            a[5] == 4 && a[6] == 4)
            return 6;
        // The two degree-zero labels may be interchanged, and the
        // degree-two line with eight inactive points may be any of three.
        if (d[0] == 0 && d[1] == 0 && d[2] == 2 && d[4] == 2 && d[5] == 4 && d[6] == 4 &&
            min(a[0], a[1]) == 0 && max(a[0], a[1]) == 4 && count(a + 2, a + 5, 8) == 1 &&
            count(a + 2, a + 5, 4) == 2 && a[5] == 4 && a[6] == 4)
            return 6;
        // The two five-vertex patterns of neighbors.md, section 3.
        if (d[2] == 2 && d[4] == 2 && d[5] == 4 && a[0] == 2 && a[1] == 2 &&
            count(a + 2, a + 5, 4) == 2 && count(a + 2, a + 5, 8) == 1 && a[5] == 4 &&
            ((d[0] == 0 && d[1] == 0 && d[6] == 4 && a[6] == 4) ||
             (d[0] == 1 && d[1] == 1 && d[6] == 6 && a[6] == 0)))
            return 4;
        // Sections 4 and 5 (first list).
        if (d[0] == 0 && d[1] == 1 && d[2] == 2 && d[3] == 3 && d[4] == 4 && d[6] == 4 &&
            a[0] == 0 && count(a + 1, a + 7, 4) == 6)
            return 6;
        if (d[0] == 0 && d[1] == 0 && d[2] == 2 && d[3] == 2 && d[4] == 3 && d[5] == 3 &&
            d[6] == 4 && min(a[0], a[1]) == 0 && max(a[0], a[1]) == 4 && a[2] == 4 && a[3] == 4 &&
            a[4] == 6 && a[5] == 6 && a[6] == 4)
            return 6;
        if (diff && type34 && popcount(positive) == 1)
            return 4;
        U required = small | type34 | (diff ? 0u : two_active);
        return required && fails(required, positive, small, type34) ? 2 : 0;
    }
    // Count the guaranteed singles among split pairs, at one degree threshold.
    int singles(int threshold) const {
        U used = 0, partners = 0;
        int sum = 0, largest = 0;
        for (int i = 0; i < 7; ++i)
            if (d[i] <= threshold && a[i]) {
                used |= bit(i);
                partners |= miss[i];
                sum += a[i];
                largest = max(largest, a[i]);
            }
        int bound = max(0, 2 * largest - sum);
        if (popcount(used) == 2 && (partners & used))
            bound = max(bound, 2 + (sum & 1));
        return bound;
    }
    // Return 3[N] - z_p and use only the largest applicable gain.
    int adjustment(int &units) const {
        if (!four_free && (d[0] > 2 || (d[0] > 0 && d[6] != 6)))
            return 0;
        int zero = 0;
        using Shape = array<pair<int, int>, 7>;
        Shape shape;
        for (int i = 0; i < 7; i++) {
            shape[i] = {d[i], a[i]};
            zero += d[i] == 0 && a[i] == 0;
        }
        sort(shape.begin(), shape.end());
        if (use_deficits) {
            auto it = deficits::surplus.find(shape);
            if (it != deficits::surplus.end()) {
                if (it->second < 0) {
                    units = -1;
                    return 0;
                }
                units = max(units, it->second);
            }
        }
        if (products) {
            // Local product bounds replace the two contraction allowances.
            if (shape == Shape{{{0, 2}, {0, 4}, {3, 2}, {3, 4}, {4, 4}, {4, 4}, {4, 4}}} ||
                shape == Shape{{{0, 3}, {0, 3}, {3, 2}, {3, 4}, {4, 4}, {4, 4}, {4, 4}}}) {
                units = -1;
                return 0;
            }
            if (shape == Shape{{{0, 0}, {1, 4}, {1, 4}, {2, 4}, {2, 8}, {4, 4}, {4, 4}}} ||
                shape == Shape{{{0, 0}, {1, 4}, {1, 4}, {2, 4}, {3, 6}, {3, 6}, {4, 4}}})
                units = max(units, 8);
            if (shape == Shape{{{0, 0}, {0, 4}, {2, 4}, {3, 6}, {3, 6}, {4, 4}, {4, 4}}} ||
                shape == Shape{{{0, 2}, {0, 2}, {2, 4}, {3, 6}, {3, 6}, {4, 4}, {4, 4}}})
                units = max(units, 6);
            if (shape == Shape{{{0, 2}, {0, 2}, {2, 5}, {3, 4}, {3, 6}, {4, 4}, {4, 4}}} ||
                shape == Shape{{{0, 2}, {0, 3}, {2, 6}, {3, 2}, {3, 6}, {4, 4}, {4, 4}}} ||
                shape == Shape{{{0, 2}, {1, 3}, {2, 6}, {3, 2}, {4, 4}, {4, 4}, {4, 4}}} ||
                shape == Shape{{{0, 2}, {0, 3}, {2, 3}, {2, 4}, {2, 8}, {4, 4}, {4, 4}}})
                units = max(units, 2);
        }
        if (separation) {
            // The degree-four separation and two surplus bounds in separation.md.
            if (shape == Shape{{{0, 2}, {0, 4}, {3, 2}, {3, 6}, {4, 2}, {4, 4}, {4, 4}}}) {
                units = -1;
                return 0;
            }
            if (shape == Shape{{{0, 2}, {0, 2}, {2, 6}, {3, 4}, {3, 6}, {4, 4}, {4, 4}}})
                units = max(units, 2);
            if (shape == Shape{{{0, 0}, {2, 4}, {2, 4}, {2, 5}, {4, 4}, {4, 4}, {4, 4}}})
                units = max(units, 4);
        }
        bool small_pair = d[1] == 0 && d[2] == 3 && d[3] == 3 && d[4] == 4 && d[6] == 4 &&
                          shape[0].second == 2 && shape[1].second == 3 &&
                          a[2] + a[3] + a[4] + a[5] + a[6] == 20;
        if (small_pair ||
            shape == Shape{{{0, 0}, {0, 4}, {3, 5}, {3, 6}, {4, 4}, {4, 4}, {4, 4}}} ||
            shape == Shape{{{0, 0}, {0, 5}, {3, 4}, {3, 4}, {4, 4}, {4, 4}, {4, 4}}} ||
            shape == Shape{{{0, 4}, {1, 0}, {3, 6}, {4, 0}, {4, 4}, {4, 4}, {4, 4}}}) {
            units = -1;
            return 0;
        }
        if (shape == Shape{{{0, 0}, {1, 4}, {1, 4}, {2, 4}, {3, 6}, {3, 6}, {4, 4}}})
            return products ? 0 : 3 - zero;
        if (shape == Shape{{{1, 4}, {2, 4}, {2, 4}, {2, 4}, {3, 6}, {4, 0}, {6, 0}}} ||
            shape == Shape{{{1, 4}, {1, 4}, {2, 4}, {2, 4}, {2, 4}, {4, 4}, {6, 0}}} ||
            shape == Shape{{{1, 4}, {1, 4}, {2, 4}, {2, 4}, {2, 8}, {4, 0}, {6, 0}}} ||
            shape == Shape{{{2, 4}, {2, 4}, {2, 4}, {2, 4}, {2, 4}, {6, 0}, {6, 0}}} ||
            shape == Shape{{{0, 0}, {0, 4}, {2, 4}, {3, 4}, {3, 6}, {4, 4}, {4, 4}}})
            units = max(units, 6);
        if (shape == Shape{{{0, 0}, {1, 4}, {2, 4}, {3, 5}, {4, 4}, {4, 4}, {4, 4}}} ||
            shape == Shape{{{0, 0}, {1, 4}, {2, 5}, {3, 5}, {4, 4}, {4, 4}, {4, 4}}} ||
            shape == Shape{{{0, 0}, {1, 5}, {2, 4}, {3, 5}, {4, 4}, {4, 4}, {4, 4}}} ||
            shape == Shape{{{0, 0}, {0, 4}, {3, 4}, {3, 5}, {4, 4}, {4, 4}, {4, 4}}} ||
            shape == Shape{{{0, 0}, {0, 4}, {3, 5}, {3, 5}, {4, 4}, {4, 4}, {4, 4}}} ||
            shape == Shape{{{0, 0}, {2, 4}, {2, 5}, {2, 5}, {4, 4}, {4, 4}, {4, 4}}})
            units = max(units, 4);
        if (shape == Shape{{{0, 0}, {1, 4}, {1, 4}, {2, 4}, {2, 8}, {4, 4}, {4, 4}}})
            return products ? 0 : 3 - zero;
        if (shape == Shape{{{0, 0}, {1, 6}, {1, 6}, {2, 4}, {2, 4}, {4, 4}, {4, 4}}})
            units = max(units, 2);
        if (shape == Shape{{{0, 2}, {0, 2}, {2, 4}, {3, 4}, {3, 6}, {4, 4}, {4, 4}}})
            units = max(units, 4);
        if (shape == Shape{{{0, 0}, {1, 4}, {2, 4}, {3, 6}, {4, 4}, {4, 4}, {4, 4}}} ||
            shape == Shape{{{0, 0}, {2, 4}, {2, 4}, {2, 6}, {4, 4}, {4, 4}, {4, 4}}})
            units = max(units, 8);
        if (shape == Shape{{{0, 0}, {0, 4}, {3, 4}, {3, 6}, {4, 4}, {4, 4}, {4, 4}}})
            units = max(units, 14);
        return -zero;
    }
    void evaluate(U tag, int sum, int c, U exempt, U small) {
        int diff = sum - 2 * (21 - e);
        int units = 0;
        if (cycles) {
            U twos = small, type34 = 0, two_active = 0;
            for (int i = 0; i < 7; i++) {
                if (a[i] == 2)
                    twos |= bit(i);
                if (d[i] == 3 && a[i] == 4)
                    type34 |= bit(i);
                if (active[i] == 2)
                    two_active |= bit(i);
            }
            // In (31) the nonedges on the two pairs have identical vectors.
            if (d[0] == 0 && d[1] == 0 && d[2] == 3 && d[3] == 3 && d[4] == 4 && d[6] == 4) {
                if (a[0] == 2 && a[1] == 2)
                    return;
                if (min(a[0], a[1]) == 0 && max(a[0], a[1]) == 4 && a[2] == 4 && a[3] == 4 &&
                    a[4] == 4 && a[5] == 4 && a[6] == 4)
                    return;
            }
            if (d[0] == 0 && d[1] == 0 && d[2] == 2 && d[3] == 3 && d[4] == 3 && d[5] == 4 &&
                d[6] == 4 && a[0] == 2 && a[1] == 2 && a[2] == 3)
                return;
            if (rejected[twos])
                return;
            units = cycle_gain(small, exempt, diff, type34, two_active);
        }
        const int factor = at_bound ? adjustment(units) : 0;
        if (units < 0)
            return;
        assignments++;
        if (!seen[tag])
            prepare(tag);
        int extra = small ? additional(small, exempt) : 0;
        for (size_t t = 0; t < certs.size(); t++) {
            Cert &p = certs[t];
            const Terms &z = cache[tag][t];
            I plus = 0;
            // If positive charges form a clique, every nonedge has at
            // least one zero-charge endpoint. Positive local excess then
            // forces at least two units of unused line excess.
            bool clique = p.use_clique && diff > 0;
            if (clique) {
                for (U x = exempt; x; x &= x - 1) {
                    if (miss[countr_zero(x)] & exempt) {
                        clique = false;
                        break;
                    }
                }
            }
            if (extra < 0 || clique)
                plus = 2 * p.tau;
            else
                for (int i = 1; i <= 4; i++)
                    if (extra & bit(i))
                        plus = max(plus, p.bonus[i]);
            plus = max(plus, units * p.tau);
            I margin = z.fixed + p.eta * diff + max(2 * p.tau * diff, c * p.tau + plus);
            for (int i = 0; i < 7; i++)
                margin += a[i] * z.coefficient[i];
            if (factor > 0 && (diff || c || plus))
                throw runtime_error("overlapping charges");
            margin += factor * p.transfer;
            if (p.odd_weight) {
                int marked = 0;
                for (int i = 0; i < 7; ++i)
                    marked += d[i] == 0 && a[i] == 3;
                int hit = p.limit_marks ? min(marked, diff) : (diff ? marked : 0);
                margin += p.odd_weight * (marked - 3 * hit);
            }
            if (p.split_weight)
                margin += p.split_weight * (singles(0) + singles(1));
            if (margin <= 0)
                throw runtime_error("point inequality");
            p.point_min = min(p.point_min, margin);
        }
    }
    // Enumerate a directly in reverse order. There is no objective-dependent
    // pruning, no dynamic program and no prescribed cap on the point excess.
    void assign(int i, U tag, U low, U zero, int c, U exempt, U small) {
        if (i < 0) {
            evaluate(tag, total[127], c, exempt, small);
            return;
        }
        U chosen = 127u ^ (bit(i + 1) - 1);
        int low_bound = 0;
        for (U s = chosen;; s = (s - 1) & chosen) {
            low_bound = max(low_bound, need[s | bit(i)] - total[s]);
            if (!s)
                break;
        }
        low_bound = max(low_bound, popcount(miss[i] & low) + popcount(miss[i] & zero) +
                                       popcount(restricted[i] & low & ~zero));
        bool low_ok = true, zero_ok = true;
        for (U x = miss[i] & chosen; x; x &= x - 1) {
            int j = countr_zero(x);
            int rem = a[j] - popcount(miss[j] & low) - popcount(miss[j] & zero) -
                      popcount(restricted[j] & low & ~zero);
            if (rem < (restricted[j] & bit(i) ? 2 : 1))
                low_ok = false;
            if (rem < 2)
                zero_ok = false;
        }
        for (int v = low_bound; v <= 12 - 2 * d[i]; v++) {
            if (v == 1 || ((even & bit(i)) && v % 2) || (v < 4 && !low_ok) || (!v && !zero_ok))
                continue;
            a[i] = v;
            active[i] = 12 - 2 * d[i] - v;
            label[i] = d[i] == 1 && !v ? 5 : d[i] == 2 && v >= 5 ? 7 : d[i];
            if (i) {
                for (U s = chosen;; s = (s - 1) & chosen) {
                    total[s | bit(i)] = total[s] + v;
                    if (!s)
                        break;
                }
            } else
                total[127] = total[126] + v;
            int fee = cost[i][v];
            assign(i - 1, tag | (label[i] != d[i] ? bit(i) : 0), low | (v < 4 ? bit(i) : 0),
                   zero | (!v ? bit(i) : 0), c + fee, exempt | (fee ? bit(i) : 0),
                   small | (v == 2 && d[i] <= 3 ? bit(i) : 0));
        }
    }
    void verify(bool patches) {
        // Both --four and --red-free invoke the result in clique/README.md.
        if (four_free) {
            for (U subset = 0; subset < 128; ++subset) {
                if (popcount(subset) != 4)
                    continue;
                U nonneighbors = 0;
                for (U x = subset; x; x &= x - 1)
                    nonneighbors |= miss[countr_zero(x)];
                if (!(nonneighbors & subset)) {
                    ++omitted;
                    return;
                }
            }
        }
        // The first exclusion is the explicit hypothesis of --red-free.
        // The second uses the vertex bound in density/README.md.
        if (red_free && d[6] == 6) {
            ++omitted_red;
            return;
        }
        if (red_free && e >= 12) {
            ++omitted_dense;
            return;
        }
        // Count disjoint nonedges directly from adjacency masks.
        if (patches) {
            for (int i = 0; i < 7; i++) {
                for (U js = miss[i]; js; js &= js - 1) {
                    int j = countr_zero(js);
                    U other = 127u ^ bit(i) ^ bit(j);
                    int pairs = 0;
                    while (other) {
                        int k = countr_zero(other);
                        other &= other - 1;
                        pairs += popcount(miss[k] & other);
                    }
                    if (pairs <= 1)
                        restricted[i] |= bit(j);
                }
                if (restricted[i] == miss[i])
                    even |= bit(i);
            }
        }
        if (cycles)
            prepare_triples();
        m = e * (e - 1) / 2;
        for (int i = 0; i < 7; i++) {
            m -= d[i] * (d[i] - 1) / 2;
            red += (d[i] == 6);
            for (int v = 0; v <= 12 - 2 * d[i]; v++) {
                int h = 12 - 2 * d[i] - v;
                cost[i][v] = (h == 1 || h == 3) ? 3 : h == 2 ? 2 : h % 2;
            }
        }
        check(2 * m >= 30 * (red - 1) + 2 * (e - 6), "red estimate");
        for (U s = 1; s < 128; s++) {
            int count = 0;
            for (U x = s; x; x &= x - 1)
                count += popcount(miss[countr_zero(x)] & s);
            need[s] = count;
        }
        assign(6, 0, 0, 0, 0, 0, 0);
    }
};

int main(int argc, char **argv) {
    const bool ruling = argc == 2 && string(argv[1]) == "--ruling";
    const bool patch = argc == 2 && string(argv[1]) == "--patch";
    const bool bridges = argc == 2 && string(argv[1]) == "--bridges";
    const bool use_cuts = bridges || (argc == 2 && string(argv[1]) == "--cuts");
    const bool use_mates = use_cuts || (argc == 2 && string(argv[1]) == "--mates");
    const bool use_odd = use_mates || (argc == 2 && string(argv[1]) == "--odd");
    const bool use_oriented = use_odd || (argc == 2 && string(argv[1]) == "--oriented");
    red_free = use_oriented || (argc == 2 && string(argv[1]) == "--red-free");
    four_free = red_free || (argc == 2 && string(argv[1]) == "--four");
    use_deficits = four_free || (argc == 2 && string(argv[1]) == "--deficits");
    products = use_deficits || (argc == 2 && string(argv[1]) == "--products");
    separation = products || (argc == 2 && string(argv[1]) == "--separation");
    at_bound = separation || (argc == 2 && string(argv[1]) == "--interval");
    cycles = at_bound || (argc == 2 && string(argv[1]) == "--cycle");
    check(ruling || patch || cycles || argc == 1,
          "usage: audit [--ruling|--patch|--cycle|--interval|--separation|--products"
          "|--deficits|--four|--red-free|--oriented|--odd|--mates|--cuts|--bridges]");
    if (cycles)
        resolution::verify();
    if (separation) {
        if (red_free)
            cout << "Assume no line on six grids. Check clique/ and density/ separately." << endl;
        const string folder = bridges      ? "bridges"
                              : use_cuts     ? "cuts"
                              : use_mates    ? "mates"
                              : use_odd      ? "odd"
                              : use_oriented ? "oriented"
                              : red_free     ? "redfree"
                              : four_free    ? "four"
                              : use_deficits ? "deficits"
                              : products     ? "products"
                                             : "separation";
        if (use_deficits) {
            auto rule = use_cuts  ? cuts::refine
                      : use_mates ? mates::refine
                      : use_odd   ? odd::refine
                                  : nullptr;
            deficits::verify("../" + folder + "/bound_shapes.txt", rule);
            if (use_mates) mates::totals.report();
            if (use_cuts) cuts::totals.report();
        }
        if (use_oriented)
            oriented::verify(use_odd);
        certs.emplace_back(0, true, folder, "bound");
        if (products)
            check(certs.front().transfer == 0, "product bound has no contraction term");
    } else if (at_bound) {
        certs.emplace_back(0, true, "interval", "low");
        certs.emplace_back(0, true, "interval", "high");
    } else if (patch || cycles) {
        certs.emplace_back(0, true, cycles ? "cycle" : "patch");
    } else if (ruling) {
        certs.emplace_back(0);
        certs.emplace_back(0, true);
    } else {
        certs.emplace_back(93);
        certs.emplace_back(94);
    }
    int count = 0;
    for (int i = 0; i < 7; i++)
        for (int j = 0; j < i; j++)
            edge_id[i][j] = edge_id[j][i] = count++;
    vector<bool> done(bit(21), false);
    for (U code = 0; code < bit(21); code++) {
        if (done[code])
            continue;
        AxisGraph h;
        for (int i = 0; i < 7; i++)
            for (int j = 0; j < i; j++) {
                if (code & bit(edge_id[i][j])) {
                    h.d[i]++;
                    h.d[j]++;
                    h.e++;
                } else {
                    h.miss[i] |= bit(j);
                    h.miss[j] |= bit(i);
                }
            }
        if (!is_sorted(h.d, h.d + 7) || find(h.d, h.d + 7, 5) != h.d + 7)
            continue;
        if (h.d[1] == 0 && h.d[2] == 4 && h.d[6] == 4)
            continue;
        array<int, 7> perm = {0, 1, 2, 3, 4, 5, 6};
        do {
            bool preserves = true;
            for (int i = 0; i < 7; i++)
                if (h.d[i] != h.d[perm[i]])
                    preserves = false;
            if (!preserves)
                continue;
            U other = 0;
            for (int i = 0; i < 7; i++)
                for (int j = 0; j < i; j++)
                    if (code & bit(edge_id[i][j]))
                        other |= bit(edge_id[perm[i]][perm[j]]);
            if (!done[other])
                ordered++;
            done[other] = true;
        } while (next_permutation(perm.begin(), perm.end()));
        graphs++;
        h.verify(patch || cycles);
        if (graphs % 100 == 0)
            cout << graphs << " graphs, " << assignments << " assignments" << endl;
    }
    check(ordered == 12417 && graphs == 587, "graph count");
    if (four_free) {
        check(omitted == 100, "four-line graph count");
        cout << omitted << " representatives excluded by the four-line theorem" << endl;
    }
    if (red_free) {
        check(omitted_red == 33 && omitted_dense == 33, "red-free census");
        cout << omitted_red << " further representatives with red lines, "
             << omitted_dense << " further representatives with twelve or more grids, "
             << graphs - omitted - omitted_red - omitted_dense << " retained" << endl;
    }
    cout << graphs << " representatives, " << assignments << " assignments" << endl;
    for (auto &p : certs) {
        p.grids();
        cout << p.title << " point minimum " << p.point_min << endl;
    }
    if (separation) {
        const auto &p = certs.front();
        const I Q = p.eta + 6 * p.tau;
        const I limit = bridges      ? 1311
                        : use_cuts     ? 1305
                        : use_mates    ? 1302
                        : use_odd      ? 1299
                        : use_oriented ? 1293
                        : red_free     ? 1287
                        : four_free    ? 1281
                        : use_deficits ? 1278
                        : products     ? 1275
                                       : 1272;
        const I gap = 99 * p.beta + 2 * Q * (2079 - limit);
        check(Q > 0 && p.alpha == 2 * Q && gap >= 0 && limit % 3 == 0, "grid cancellation");
        if (red_free)
            cout << "Under the no-red-line hypothesis, ";
        cout << "Q = " << Q << ", gap at n = " << limit << " is " << gap
             << ", hence n >= " << limit + 3 << "." << endl;
        return 0;
    }
    if (at_bound) {
        for (const auto &p : certs) {
            const bool low = p.title == "low";
            const I g = low ? 91 : 93;
            const I Q = p.eta + 6 * p.tau;
            const I slope = 9 * p.alpha - 18 * Q;
            const I gap = slope * g + 99 * p.beta + 2 * (2079 - 1272) * Q;
            check(Q > 0 && gap > 0 && (low ? slope < 0 : slope > 0), "interval test");
            cout << p.title << " gap at g = " << g << " is " << gap << ", slope " << slope << endl;
        }
        check(2 * (1272 - 2079 + 9 * 92) == 42, "remaining excess");
        cout << "If n = 1272, then g = 92 and D = 42." << endl;
        return 0;
    }
    if (cycles) {
        const auto &p = certs.front();
        I Q = p.eta + 6 * p.tau;
        check(Q > 0 && 9 * p.alpha == 18 * Q && 99 * p.beta == -1620 * Q, "cycle summation");
        check(2 * 2079 - 1620 == 2 * 1269 && 1269 % 3 == 0, "cycle split");
        cout << "D > 18g - 1620, n > 1269, 3 | n, n >= 1272." << endl;
        return 0;
    }
    if (patch) {
        const auto &p = certs.front();
        const I Q = p.eta + 6 * p.tau;
        check(Q > 0 && 36 * p.alpha == 81 * Q && 396 * p.beta == -7426 * Q, "patch summation");
        check(2079 - 9 * 91 > 1254 && 8 * 2079 - 7426 + 9 * 92 > 8 * 1254 && 1254 % 3 == 0,
              "patch split");
        cout << "4D > 81g - 7426, 8n > 9206 + 9g, n >= 1257." << endl;
        return 0;
    }
    if (ruling) {
        const auto &p = certs.front();
        const I Q = p.eta + 6 * p.tau;
        check(Q > 0 && 9 * p.alpha == 22 * Q && 99 * p.beta == -2036 * Q, "summation");
        check(2079 - 9 * 92 == 1251 && 1061 + 2 * 93 == 1247 && 1061 + 2 * 94 > 1248, "case split");
        cout << "D > 22g - 2036, n > 1061 + 2g, n >= 1248." << endl;
        const auto &q = certs.back();
        const I unit = q.eta + 6 * q.tau;
        check(unit > 0 && 45 * q.alpha == 102 * unit &&
                  5 * (9 * 93 * q.alpha + 99 * q.beta) == 60 * unit,
              "clique summation");
        check(2079 - 9 * 92 == 1251 && 1248 % 3 == 0, "final split");
        cout << "5(n - 1248) > 6(g - 93), n >= 1251." << endl;
        return 0;
    }
    // The pointwise red estimate checked above and M <= n give the bound
    // on R when n <= 1242 and g >= 94. The remaining gap is affine in g.
    const I limit = 1242;
    I maxred = (2 * limit + 42 * 99 - 18 * 94) / 90;
    check(maxred == 55 && limit == 2079 - 9 * 93, "global bounds");
    for (auto &p : certs) {
        I g = p.g;
        I D = 2 * (limit - 2079 + 9 * g);
        I Q = p.eta + 6 * p.tau;
        I gap = 9 * g * p.alpha + 99 * p.beta - Q * D;
        check(gap > 0, "case not excluded");
        cout << "g = " << g << ", D <= " << D << ", gap " << gap << endl;
        if (g == 94) {
            I slope = 9 * p.alpha - 3 * maxred * p.gamma - 18 * Q;
            check(slope >= 0, "negative slope");
            cout << "gap grows by at least " << slope << " per additional grid" << endl;
        }
    }
    cout << "With 3 | n, this proves n >= 1245." << endl;
}
