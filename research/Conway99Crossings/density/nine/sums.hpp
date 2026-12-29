// Exact tests for sums of short lists. A hash collision never counts as equality.
#pragma once
#include "data.hpp"
#include <memory>

namespace nine {
struct Term {
    int n = 0;
    Word value[6];
    Count label[6];
    void put(Word v, Count bits = 0) {
        for (int j = 0; j < n; j++)
            if (value[j] == v) {
                label[j] |= bits;
                return;
            }
        if (n == 6) throw std::logic_error("subset count");
        value[n] = v;
        label[n] = bits;
        ++n;
    }
};

// The largest product before splitting is 4^12. A k-subset has at most
// 4^k choices. Putting the next factor on the smaller side keeps the
// larger product <= sqrt(6 * 4^12). Endpoint sums have only six factors.
class Join {
    struct Item {
        Word value;
        Count label;
    };
    struct Entry {
        Word value, last;
        Count label;
    };
    static constexpr int capacity = 16384;
    std::unique_ptr<Item[]> x{new Item[capacity]}, y{new Item[capacity]};
    std::unique_ptr<Entry[]> table{new Entry[65536]{}};
    Word stamp = 0;

    static Word hash(Word v) { return (v * 3317698957u) >> 16; }
    void start() {
        if (!++stamp) {
            std::fill_n(table.get(), 65536, Entry{});
            stamp = 1;
        }
    }
    Entry& position(Word v) {
        Word k = hash(v);
        while (table[k].last == stamp && table[k].value != v) k = (k + 1) & 65535u;
        return table[k];
    }
    static void step(Item* w, int& n, const Term& t) {
        if (n * t.n > capacity) throw std::logic_error("sum array");
        for (int j = t.n - 1; j >= 0; j--)
            for (int i = 0; i < n; i++)
                w[j * n + i] = {w[i].value + t.value[j], w[i].label | t.label[j]};
        n *= t.n;
    }

  public:
    // The label of a solution is the union of its terms' labels.
    // Return the union over all solutions. The caller uses nonzero labels
    // on every option, or handles the empty sum separately.
    Count supported(Word target, const Term* terms, int size, Count full) {
        Item *a = x.get(), *b = y.get();
        a[0] = b[0] = {0, 0};
        int n = 1, m = 1;
        for (int j = 0; j < size; j++) {
            if (n <= m)
                step(a, n, terms[j]);
            else
                step(b, m, terms[j]);
        }
        if (n > m) {
            std::swap(n, m);
            std::swap(a, b);
        }
        Count out = 0;
        if (n * m <= 160) {
            for (int j = 0; j < m; j++)
                for (int i = 0; i < n; i++)
                    if (a[i].value + b[j].value == target) {
                        out |= a[i].label | b[j].label;
                        if (out == full) return out;
                    }
        } else {
            start();
            for (int i = 0; i < n; i++) {
                auto& e = position(a[i].value);
                if (e.last == stamp)
                    e.label |= a[i].label;
                else
                    e = {a[i].value, stamp, a[i].label};
            }
            for (int j = 0; j < m; j++) {
                auto& e = position(target - b[j].value);
                if (e.last == stamp) {
                    out |= e.label | b[j].label;
                    if (out == full) return out;
                }
            }
        }
        return out;
    }
};

class IndividualTest {
    std::unique_ptr<Word[]> x{new Word[16384]}, y{new Word[16384]}, seen{new Word[65536]{}};
    Word stamp = 0;
    std::array<int, 84> order;
    struct Query {
        int group, k;
    };
    struct Requirements {
        int n = 0;
        Query items[12];
        Term own;
    };
    struct Prepared {
        Requirements row[4];
        Term give[21][5];
    };
    std::vector<Prepared> lookup;
    const Data& data;
    static void expand(Word* a, int& n, const Term& t) {
        if (n * t.n > 16384) throw std::logic_error("sum array");
        for (int j = t.n - 1; j >= 0; j--)
            for (int i = 0; i < n; i++) a[j * n + i] = a[i] + t.value[j];
        n *= t.n;
    }
    static Word bucket(Word v) { return (v * 3317698957u) >> 16; }
    bool possible(int e, int x0, const Selection& take) {
        int id = take[e];
        auto& u = lookup[id].row[x0];
        Word need = 0u - 4u * data[id].sum[std::size_t(1) << x0];
        Word *a = x.get(), *b = y.get();
        int n = 1, m = 1;
        a[0] = b[0] = 0;
        for (int j = 0; j < u.n; j++) {
            auto [h, k] = u.items[j];
            auto& t = h == e ? u.own : lookup[take[h]].give[e][k];
            if (!t.n) return false;
            if (t.n == 1) {
                need -= t.value[0];
                continue;
            }
            if (n <= m)
                expand(a, n, t);
            else
                expand(b, m, t);
        }
        if (n * m <= 128) {
            for (int i = 0; i < n; i++)
                for (int j = 0; j < m; j++)
                    if (a[i] + b[j] == need) return true;
        } else {
            if (!++stamp) {
                std::fill_n(seen.get(), 65536, 0);
                stamp = 1;
            }
            for (int i = 0; i < n; i++) seen[bucket(a[i])] = stamp;
            for (int j = 0; j < m; j++)
                if (seen[bucket(need - b[j])] == stamp) {
                    for (int i = 0; i < n; i++)
                        if (a[i] + b[j] == need) return true;
                }
        }
        return false;
    }

  public:
    IndividualTest(const Domains& opts, const Data& input) : lookup(input.size()), data(input) {
        std::iota(order.begin(), order.end(), 0);
        for (int e = 0; e < 21; e++)
            for (int id : opts[e]) {
                auto& item = lookup[id];
                auto& c = data[id];
                auto fill = [&](Term& t, unsigned choices) {
                    for (unsigned m = choices; m; m &= m - 1) t.put(c.sum[std::countr_zero(m)]);
                };
                for (int h = 0; h < 21; h++)
                    if (h != e)
                        for (int k = 1; k <= 4; k++) fill(item.give[h][k], c.subsets[h][k]);
                for (int x0 = 0; x0 < 4; x0++) {
                    auto& u = item.row[x0];
                    fill(u.own, c.internal[x0]);
                    for (int h = 0; h < 21; h++)
                        if (c.demand[x0][h]) u.items[u.n++] = {h, c.demand[x0][h]};
                }
            }
    }
    bool check(const Selection& take) {
        for (int k = 0; k < 84; k++) {
            int id = order[k];
            if (!possible(id / 4, id % 4, take)) {
                std::swap(order[k], order[k / 2]);
                return false;
            }
        }
        return true;
    }
};
} // namespace nine
