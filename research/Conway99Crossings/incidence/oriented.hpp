// Check the directed exclusions independently of the weights in oriented.py.
// Included after deficits.hpp. See oriented.md and odd.md.
#pragma once

namespace oriented {
using Arc = pair<int, int>;
using Row = vector<int>;

// For each possible four-row sum, bound every raw product separately.
struct Bounds {
    Row low, high;
    void add(const array<Row, 4>& block, int n) {
        if (low.empty()) {
            low.assign(n * n, 1000);
            high.assign(n * n, -1000);
        }
        for (int i = 0; i < n; ++i)
            for (int j = i; j < n; ++j) {
                int x = 0;
                for (const auto& r : block) x += r[i] * r[j];
                int k = i * n + j;
                low[k] = min(low[k], x);
                high[k] = max(high[k], x);
            }
    }
};
using Catalog = map<Row, Bounds>;
using Options = vector<vector<const Catalog::value_type*>>;

struct Test {
    const vector<Arc>& arcs;
    int n;
    vector<Catalog> data;
    Row grid_low, grid_high;
    vector<const Catalog::value_type*> chosen;
    int matrices = 0;
    bool square = false;

    explicit Test(const vector<Arc>& f)
        : arcs(f), n(int(f.size())), data(n), grid_low(n * n), grid_high(n * n), chosen(n) {}

    vector<Row> enumerate(int a, int b, int& own) const {
        own = -1;
        int last[14]{}, total[14]{};
        for (int k = 0; k < n; ++k) {
            auto [i, j] = arcs[k];
            last[i] = last[7 + j] = k;
            if (min(i, j) == a && max(i, j) == b) own = k;
        }
        vector<Row> rows;
        Row row(n);
        auto visit = [&](auto&& self, int k) -> void {
            if (k == n) {
                rows.push_back(row);
                return;
            }
            auto [i, j] = arcs[k];
            int lower = -3, upper = 1;
            if (k == own) {
                lower = 1;
            } else if (i == a || i == b || j == a || j == b) {
                upper = 0;
                lower = own >= 0 && (arcs[own].first == i || arcs[own].second == j) ? -1 : 0;
            }
            for (int x = lower; x <= upper; ++x) {
                if (last[i] == k && total[i] + x != 0) continue;
                if (last[7 + j] == k && total[7 + j] + x != 0) continue;
                row[k] = x;
                total[i] += x;
                total[7 + j] += x;
                self(self, k + 1);
                total[i] -= x;
                total[7 + j] -= x;
            }
        };
        visit(visit, 0);
        return rows;
    }

    void group(int a, int b) {
        int own;
        auto rows = enumerate(a, b, own);
        // Permuting the four rows cannot change these sums and products.
        Bounds grid;
        array<Row, 4> block;
        Row sum(n), zero(n);
        auto fill = [&](auto&& self, int k, size_t start) -> void {
            if (k == 4) {
                if (own >= 0)
                    data[own][sum].add(block, n);
                else if (sum == zero)
                    grid.add(block, n);
                return;
            }
            for (size_t j = start; j < rows.size(); ++j) {
                block[k] = rows[j];
                for (int t = 0; t < n; ++t) sum[t] += block[k][t];
                self(self, k + 1, j);
                for (int t = 0; t < n; ++t) sum[t] -= block[k][t];
            }
        };
        fill(fill, 0, 0);
        if (own < 0) {
            check(!grid.low.empty(), "grid block");
            for (int i = 0; i < n; ++i)
                for (int j = i; j < n; ++j) {
                    int k = i * n + j;
                    grid_low[k] += grid.low[k];
                    grid_high[k] += grid.high[k];
                }
        }
    }

    void reject() {
        ++matrices;
        if (square) {
            // Each diagonal is 4. Four consecutive products of -4 force
            // alternating signs on a square, impossible by alternation.md.
            const int labels[] = {0, 1, 3, 4, 0};
            int edge[4]{};
            for (int t = 0; t < 4; ++t) {
                int a = labels[t], b = labels[t + 1];
                auto pos = find_if(arcs.begin(), arcs.end(), [&](Arc f) {
                    return f == Arc{a, b} || f == Arc{b, a};
                });
                check(pos != arcs.end(), "missing square edge");
                edge[t] = int(pos - arcs.begin());
            }
            for (int t = 0; t < 4; ++t) {
                int i = edge[t], j = edge[(t + 1) % 4];
                check(chosen[i]->first[i] == 4 && chosen[i]->first[j] == -4, "square product");
            }
            return;
        }
        for (int i = 0; i < n; ++i)
            for (int j = i; j < n; ++j) {
                int k = i * n + j;
                int lower = grid_low[k], upper = grid_high[k];
                for (auto t : chosen) {
                    lower += t->second.low[k];
                    upper += t->second.high[k];
                }
                int required = 7 * chosen[i]->first[j];
                if (required < lower || required > upper) return;
            }
        throw runtime_error("unresolved symmetric matrix in the oriented test");
    }

    void extend(const Options& options, int left) {
        if (!left) {
            reject();
            return;
        }
        int i = -1;
        for (int j = 0; j < n; ++j)
            if (!chosen[j] && (i == -1 || options[j].size() < options[i].size())) i = j;
        check(i >= 0, "matrix recursion");
        for (auto t : options[i]) {
            chosen[i] = t;
            bool valid = true;
            Options next(n);
            for (int j = 0; j < n; ++j) {
                if (chosen[j]) continue;
                for (auto u : options[j])
                    if (u->first[i] == t->first[j]) next[j].push_back(u);
                if (next[j].empty()) {
                    valid = false;
                    break;
                }
            }
            if (valid) extend(next, left - 1);
            chosen[i] = nullptr;
        }
    }

    int count() {
        for (int a = 0; a < 7; ++a)
            for (int b = a + 1; b < 7; ++b) group(a, b);
        Options options(n);
        for (int i = 0; i < n; ++i)
            for (const auto& item : data[i]) options[i].push_back(&item);
        extend(options, n);
        return matrices;
    }
};

inline void exclude(const deficits::Shape& shape, int expected, int grams, bool square = false) {
    // All deficits on these shapes must be even. Only two labels have
    // intermediate row sums, so a mixed pair cannot occur (see oriented.md).
    int sum = 0, partial = 0, in[7]{}, out[7]{};
    for (int i = 0; i < 7; ++i) {
        auto [d, a] = shape[i];
        sum += d + a;
        check(a % 2 == 0 && 0 <= a && a <= 2 * (6 - d), "deficit parity");
        partial += 0 < a && a < 2 * (6 - d);
        in[i] = 6 - d - a / 2;
        out[i] = a / 2;
    }
    check(sum == 42 && partial <= 2, "orientation hypothesis");
    unsigned targets[7]{};
    int graphs = 0, matrices = 0;
    auto fill = [&](auto&& self, int i) -> void {
        if (i == 7) {
            for (int x : in) if (x) return;
            vector<Arc> arcs;
            for (int j = 0; j < 7; ++j)
                for (int k = 0; k < 7; ++k)
                    if ((targets[j] >> k) & 1u) arcs.emplace_back(j, k);
            ++graphs;
            Test test(arcs);
            test.square = square;
            matrices += test.count();
            return;
        }
        unsigned allowed = 0;
        for (int j = 0; j < 7; ++j)
            if (in[j] > 0 && i != j && (j > i || !((targets[j] >> i) & 1u))) allowed |= 1u << j;
        for (unsigned s = 0; s < 128; ++s) {
            if ((s & ~allowed) || popcount(s) != out[i]) continue;
            targets[i] = s;
            for (int j = 0; j < 7; ++j) in[j] -= int((s >> j) & 1u);
            self(self, i + 1);
            for (int j = 0; j < 7; ++j) in[j] += int((s >> j) & 1u);
        }
    };
    fill(fill, 0);
    check(graphs == expected && matrices == grams, "oriented count");
    check(deficits::surplus.emplace(shape, -1).second, "duplicate oriented shape");
    cout << graphs << " oriented assignments, " << matrices << " symmetric matrices, none left" << endl;
}

inline void verify(bool include_square = false) {
    exclude({{{1, 0}, {1, 4}, {2, 4}, {2, 8}, {4, 0}, {4, 4}, {4, 4}}}, 3, 7);
    exclude({{{0, 4}, {1, 0}, {2, 4}, {2, 8}, {3, 6}, {4, 0}, {4, 4}}}, 1, 14);
    if (include_square)
        exclude({{{0, 4}, {2, 0}, {2, 4}, {2, 8}, {4, 0}, {4, 4}, {4, 4}}}, 2, 2, true);
}
} // namespace oriented
