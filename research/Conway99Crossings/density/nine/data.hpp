// Local data for the ten-grid test at a point on no red line.
#pragma once
#include "../layers.hpp"
#include <cstdint>
#include <limits>
#include <unordered_map>

namespace nine {
using namespace grids;
using Count = std::uint64_t;
using Word = std::uint32_t;
using Selection = std::array<int, 21>;
using Gram = std::array<Row, width>;
using Domains = std::array<std::vector<int>, 21>;
constexpr int dim = 11;
constexpr int coordinates = 4;
static_assert(width >= dim);

inline void add_count(Count& a, Count b) {
    if (a > std::numeric_limits<Count>::max() - b) throw std::overflow_error("path count");
    a += b;
}

struct Projection {
    std::array<int, coordinates> columns{};
    explicit Projection(const Edges& f) {
        if (f.size() != dim) throw std::logic_error("expected eleven non-grid groups");
        // The seven incidence equations have a nonsingular minor modulo
        // three. The same minor is nonsingular over Q.
        int a[7][dim]{};
        for (int j = 0; j < dim; j++)
            for (int u : pairs[f[j]]) a[u][j] = 1;
        int p = 0;
        std::vector<int> free;
        for (int j = 0; j < dim; j++) {
            int i = p;
            while (i < 7 && a[i][j] == 0) ++i;
            if (i == 7) {
                free.push_back(j);
                continue;
            }
            std::swap(a[p], a[i]);
            int factor = a[p][j];
            for (int k = j; k < dim; k++) a[p][k] = a[p][k] * factor % 3;
            for (int h = p + 1; h < 7; h++) {
                int mult = 3 - a[h][j];
                for (int k = j; k < dim; k++) a[h][k] = (a[h][k] + mult * a[p][k]) % 3;
            }
            ++p;
        }
        if (p != 7 || free.size() != coordinates) throw std::logic_error("rank");
        std::copy(free.begin(), free.end(), columns.begin());
    }

    // Unsigned arithmetic throughout. For equality tests the coefficients
    // of the difference have absolute value less than 256.
    Word pack(const Row& r) const {
        Word v = 0;
        for (int j : columns) v = 256u * v + Word(r[j]);
        return v;
    }
};

struct Symmetries {
    using Map = std::array<int, dim>;
    std::vector<Map> group;
    explicit Symmetries(const Edges& f) {
        int index[7][7]{};
        for (int j = 0; j < dim; j++) {
            auto [a, b] = pairs[f[j]];
            index[a][b] = index[b][a] = 1 + j;
        }
        std::array<int, 7> p{0, 1, 2, 3, 4, 5, 6};
        do {
            Map m{};
            bool ok = true;
            for (int j = 0; j < dim; j++) {
                auto [a, b] = pairs[f[j]];
                m[j] = index[p[a]][p[b]] - 1;
                if (m[j] < 0) {
                    ok = false;
                    break;
                }
            }
            if (ok) group.push_back(m);
        } while (std::next_permutation(p.begin(), p.end()));
        if (group.empty()) throw std::logic_error("identity");
    }
    // Return orbit size for the lexicographically first Gram matrix, 0 otherwise.
    Count orbit(const Gram& g) const {
        int stabilizer = 0;
        for (auto& m : group) {
            int cmp = 0;
            for (int a = 0; a < dim && !cmp; a++)
                for (int b = a; b < dim && !cmp; b++) cmp = g[m[a]][m[b]] - g[a][b];
            if (cmp < 0) return 0;
            if (!cmp) ++stabilizer;
        }
        if (!stabilizer || group.size() % stabilizer) throw std::logic_error("orbit");
        return group.size() / stabilizer;
    }
};

constexpr int mixed = dim * (dim + 1) / 2, bounds = mixed + dim * (dim - 1);
using Wide = std::array<short, bounds>;
constexpr int slot(int i, int j) {
    return i * dim - i * (i - 1) / 2 + (j - i);
}
inline Wide expand(const Moment& m) {
    Wide out{};
    std::copy_n(m.begin(), mixed, out.begin());
    int t = mixed;
    for (int i = 0; i < dim; i++)
        for (int j = i + 1; j < dim; j++)
            for (int s : {-1, 1})
                out[t++] = short(m[slot(i, i)] + m[slot(j, j)] + 2 * s * m[slot(i, j)]);
    return out;
}

// A block of four rows, kept in the order chosen by layers.hpp.
struct Candidate {
    const Block* rows;
    Wide moment;
    int demand[4][21]{};
    unsigned subsets[21][5]{}; // bit m permits neighbour subset m, seen from another group
    unsigned internal[4]{};
    Word sum[16]{};
    explicit Candidate(const Pattern& pat) : rows(&pat.block), moment(expand(pat.moment)) {}
    void prepare(int e, const Selection& pos, const Projection& proj) {
        for (unsigned m = 1; m < 16; m++)
            sum[m] = sum[m & (m - 1)] + proj.pack((*rows)[std::countr_zero(m)]);
        for (int h = 0; h < 21; h++) {
            unsigned live = 0, must = 0;
            for (int x = 0; x < 4; x++) {
                int d = (e == h ? 2 : 1 - overlap(e, h)) - (pos[h] < 0 ? 0 : (*rows)[x][pos[h]]);
                if (d < 0 || d > 4) throw std::logic_error("marginal range");
                if (d) live |= 1u << x;
                if (d == 4) must |= 1u << x;
                demand[x][h] = d;
            }
            for (unsigned m = 0; m < 16; m++)
                if (!(m & ~live) && (m & must) == must) {
                    subsets[h][std::popcount(m)] |= 1u << m;
                }
            if (h == e)
                for (int x = 0; x < 4; x++) {
                    for (unsigned m = 0; m < 16; m++)
                        if (!(m >> x & 1u) && !(m & ~live) && std::popcount(m) == demand[x][e])
                            internal[x] |= 1u << m;
                    if (!internal[x]) throw std::logic_error("internal degree");
                }
        }
        for (auto& row : demand)
            if (std::accumulate(row, row + 21, 0) != 12) throw std::logic_error("corner degree");
    }
};
using Data = std::vector<Candidate>;
} // namespace nine
