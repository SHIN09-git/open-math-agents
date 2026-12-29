// First part of the four-line test. Standard C++20, no input files.
// Write the surviving multisets of six partitions to stdout for finish.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using namespace std;
using Mask = uint32_t;
using Pairs = uint64_t;
using Graph = array<Mask, 19>;
using Class = array<Mask, 4>;
using Cover = array<Class, 6>;
constexpr Mask corners = (1u << 12) - 1;

void require(bool condition, const char *why) {
    if (!condition)
        throw runtime_error(why);
}

void toggle(Graph &adj, int i, int j) {
    adj[i] ^= 1u << j;
    adj[j] ^= 1u << i;
}

struct Counts {
    int labeled = 0, orbits = 0, with_cover = 0, covers = 0;
    int64_t partitions = 0;
} counts;

// One support H. The two masks in the cover search mark quotas >= 1 and 2.
// A partition uses twelve distinct unordered pairs of corners.
struct Resolutions {
    const Graph &adj;
    int id[12][12]{}, size = 0;
    Pairs once = 0, twice = 0;

    struct Block {
        Mask triple, saturated;
        Pairs pairs;
    };
    array<vector<Block>, 12> blocks;
    struct Partition {
        Class cells;
        Pairs pairs;
    };
    vector<Partition> parts;
    array<vector<int>, 64> through;
    vector<int> order;
    set<Cover> solutions;
    bool repeatable = false;

    explicit Resolutions(const Graph &a) : adj(a) {}

    void make_blocks() {
        for (int i = 0; i < 12; ++i)
            for (int j = i + 1; j < 12; ++j) {
                int q = 2 - int(adj[i] >> j & 1) - popcount(adj[i] & adj[j]);
                require(0 <= q && q <= 2, "pair quota");
                id[i][j] = q ? size : -1;
                if (q) {
                    require(size < 64, "pair mask capacity");
                    (q == 1 ? once : twice) |= Pairs(1) << size++;
                }
            }
        require(popcount(once) + 2 * popcount(twice) == 72, "total pair quota");

        for (int i = 0; i < 12; ++i)
            for (int j = i + 1; j < 12; ++j)
                for (int k = j + 1; k < 12; ++k) {
                    if (min({id[i][j], id[i][k], id[j][k]}) < 0)
                        continue;
                    Mask b = (1u << i) | (1u << j) | (1u << k), full = 0;
                    bool ok = true;
                    for (int v = 0; v < 19; ++v) {
                        int n = popcount(adj[v] & b);
                        if (n + int(b >> v & 1) > 2)
                            ok = false;
                        if (n == 2 && v < 12)
                            full |= 1u << v;
                    }
                    if (ok) {
                        Pairs p = (Pairs(1) << id[i][j]) | (Pairs(1) << id[i][k]) |
                                  (Pairs(1) << id[j][k]);
                        blocks[i].push_back({b, full, p});
                    }
                }
    }

    Class cells{}, full{};
    bool square() const {
        // In our four-cell numbering the three oppositions are i -> i XOR k.
        // A corner already supplying two common neighbours with cell i
        // must belong to its opposite cell, never a side neighbour.
        for (int k : {1, 2, 3}) {
            bool ok = true;
            for (int i = 0; i < 4; ++i)
                if (full[i] & ~cells[i ^ k])
                    ok = false;
            if (ok)
                return true;
        }
        return false;
    }

    void partition(int depth, Mask left, Pairs pairs) {
        if (!left) {
            if (!square())
                return;
            require(depth == 4 && popcount(pairs) == 12, "partition size");
            if (!(pairs & once))
                repeatable = true;
            int n = int(parts.size());
            parts.push_back({cells, pairs});
            for (Pairs p = pairs; p; p &= p - 1)
                through[countr_zero(p)].push_back(n);
            return;
        }
        for (const Block &b : blocks[countr_zero(left)]) {
            if (b.triple & ~left)
                continue;
            cells.at(depth) = b.triple;
            full.at(depth) = b.saturated;
            partition(depth + 1, left ^ b.triple, pairs | b.pairs);
        }
    }

    Cover chosen{};
    void resolve(int depth, Pairs left, Pairs second) {
        if (!left) {
            require(!second && depth == 6, "incomplete cover");
            Cover copy = chosen;
            sort(copy.begin(), copy.end());
            solutions.insert(copy);
            return;
        }
        Pairs pivot = left & ~second;
        if (!pivot) {
            // Only double quotas remain. Any possible next class must
            // consist entirely of pairs with original quota two.
            if (!repeatable)
                return;
            pivot = left;
        }
        for (int i : order) {
            if (!(pivot >> i & 1))
                continue;
            for (int j : through[i]) {
                Pairs p = parts[j].pairs;
                if (p & ~left)
                    continue;
                chosen.at(depth) = parts[j].cells;
                resolve(depth + 1, left & ~(p & ~second), second & ~p);
            }
            return;
        }
        throw runtime_error("missing pivot");
    }

    void run() {
        make_blocks();
        partition(0, corners, 0);
        counts.partitions += int64_t(parts.size());
        order.resize(size);
        iota(order.begin(), order.end(), 0);
        sort(order.begin(), order.end(), [&](int i, int j) {
            return through[i].size() < through[j].size();
        });
        resolve(0, once | twice, twice);
        if (!solutions.empty())
            ++counts.with_cover;
        for (const auto &cover : solutions) {
            ++counts.covers;
            for (int i = 0; i < 12; ++i)
                cout << (adj[i] & corners) << ' ';
            for (const Class &part : cover)
                for (Mask b : part)
                    cout << b << ' ';
            cout << '\n';
        }
    }
};

// Corners 0..11, endpoints 12..17, centre 18. The ordered pairs of lines
// indexing groups of four corners are (0,1), (1,2), (2,0).
struct Supports {
    Graph adj{};
    struct Symmetry {
        array<int, 12> image{}, inverse{};
    };
    vector<Symmetry> sym;

    Supports() {
        int corner[6][6]{};
        array<int, 12> first{}, second{};
        for (int i = 0; i < 3; ++i) {
            toggle(adj, 12 + 2 * i, 13 + 2 * i);
            toggle(adj, 18, 12 + 2 * i);
            toggle(adj, 18, 13 + 2 * i);
            for (int j = 0; j < 4; ++j) {
                int x = 4 * i + j, u = 2 * i + j / 2, v = 2 * ((i + 1) % 3) + j % 2;
                first[x] = u;
                second[x] = v;
                corner[u][v] = corner[v][u] = x;
                toggle(adj, x, 12 + u);
                toggle(adj, x, 12 + v);
            }
        }
        array<int, 3> s{0, 1, 2};
        do {
            for (int f = 0; f < 8; ++f) {
                auto move_end = [&](int x) {
                    return 2 * s[x / 2] + ((x & 1) ^ ((f >> (x / 2)) & 1));
                };
                Symmetry g;
                for (int i = 0; i < 12; ++i) {
                    int j = corner[move_end(first[i])][move_end(second[i])];
                    g.image[i] = j;
                    g.inverse[j] = i;
                }
                for (int i = 0; i < 12; ++i)
                    require(g.inverse[g.image[i]] == i, "corner permutation");
                sym.push_back(g);
            }
        } while (next_permutation(s.begin(), s.end()));
    }

    bool canonical() const {
        for (const auto &g : sym) {
            for (int i = 0; i < 12; ++i) {
                Mask transformed = 0;
                for (Mask r = adj[g.image[i]] & corners; r; r &= r - 1)
                    transformed |= 1u << g.inverse[countr_zero(r)];
                Mask original = adj[i] & corners;
                if (transformed < original)
                    return false;
                if (transformed > original)
                    break;
            }
        }
        return true;
    }

    // Adding uv makes u a new common neighbour of v and every old
    // neighbour of u. The test at v is symmetric.
    bool side_ok(int u, int v) const {
        for (Mask r = adj[u]; r; r &= r - 1) {
            int w = countr_zero(r);
            if (int(adj[w] >> v & 1) + popcount(adj[w] & adj[v]) >= 2)
                return false;
        }
        return true;
    }

    void visit(int i, int start) {
        while (i < 12 && popcount(adj[i]) == 4) {
            ++i;
            start = 0;
        }
        if (i == 12) {
            ++counts.labeled;
            if (canonical()) {
                ++counts.orbits;
                Resolutions(adj).run();
            }
            return;
        }
        for (int j = max(i + 1, start); j < 12; ++j) {
            if (popcount(adj[j]) == 4 || popcount(adj[i] & adj[j]) > 1)
                continue;
            if (!side_ok(i, j) || !side_ok(j, i))
                continue;
            toggle(adj, i, j);
            visit(i, j + 1);
            toggle(adj, i, j);
        }
    }
};

int main() {
    Supports().visit(0, 0);
    cout << "END " << counts.labeled << ' ' << counts.orbits << ' ' << counts.partitions
         << ' ' << counts.with_cover << ' ' << counts.covers << endl;
    require(bool(cout), "output error");
}
