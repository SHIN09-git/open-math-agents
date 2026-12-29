// Check possible adjacencies between the 21 groups of four corners.
// Every row has a coordinate for each edge of F. Unused slots are zero.
#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

namespace grids {
inline constexpr int width = 10;  // At most ten non-grid pairs in these two tests.
using Row = std::array<int, width>;
using Block = std::array<Row, 4>;
using Table = std::array<Block, 21>;
using Pair = std::array<int, 2>;
using Margins = std::array<int, 4>;
using Matrix = std::array<unsigned, 4>;  // Four row masks.
using Option = std::array<Matrix, 2>;    // Matrix and transpose.

inline const std::array<Pair, 21> pairs = [] {
    std::array<Pair, 21> p{};
    int k = 0;
    for (int i = 0; i < 7; ++i)
        for (int j = i + 1; j < 7; ++j) p[k++] = {i, j};
    return p;
}();

inline int overlap(int i, int j) {
    auto [a,b] = pairs[i];
    auto [c,d] = pairs[j];
    return (a == c) + (a == d) + (b == c) + (b == d);
}

inline Row operator+(Row a, const Row& b) {
    for (int j = 0; j < width; ++j) a[j] += b[j];
    return a;
}

inline Row operator-(Row a, const Row& b) {
    for (int j = 0; j < width; ++j) a[j] -= b[j];
    return a;
}

inline Margins degrees(const Matrix& m) {
    Margins d{};
    for (int i = 0; i < 4; ++i) d[i] = std::popcount(m[i]);
    return d;
}

struct Catalog {
    std::map<std::array<Margins,2>, std::vector<Option>> cross;
    std::map<Margins, std::vector<Option>> local;

    Catalog() {
        for (unsigned z = 0; z < 65536; ++z) {
            Matrix a{}, b{};
            bool loop = false;
            for (int i = 0; i < 4; ++i) {
                a[i] = (z >> (4*i)) & 15u;
                if ((a[i] >> i) & 1u) loop = true;
                for (int j = 0; j < 4; ++j) b[j] |= ((a[i] >> j) & 1u) << i;
            }
            cross[{degrees(a), degrees(b)}].push_back({a,b});
            if (!loop && a == b) local[degrees(a)].push_back({a,b});
        }
    }
};

struct Link {
    int left, right;
    std::vector<Option> choices;
    int side(int e) const { return int(e != left); }
    int other(int e) const { return e == left ? right : left; }
};

// Each option specifies a whole 4 by 4 adjacency matrix. At a given
// vertex the required sum of neighbouring row vectors is -4 times its row.
class Neighbours {
    std::array<std::array<Row,16>,21> subset{};
    std::vector<Link> links;
    std::array<std::vector<int>,21> incident;
    std::set<int> queue;

    Row value(const Link& g, int e, int x, const Option& o) const {
        return subset[g.other(e)][o[g.side(e)][x]];
    }

    bool filter(int e, int x, Row target) {
        std::vector<int> indices;
        std::vector<std::set<Row>> terms;
        for (int l : incident[e]) {
            const auto& g = links[l];
            std::set<Row> possible;
            for (const auto& o : g.choices) possible.insert(value(g, e, x, o));
            if (possible.empty()) return false;
            if (possible.size() == 1) target = target - *possible.begin();
            else {
                indices.push_back(l);
                terms.push_back(std::move(possible));
            }
        }
        // Use suffix sums. A value is retained if at least one prefix
        // can be completed after that choice.
        const int m = int(indices.size());
        std::vector<std::set<Row>> suffix(m + 1);
        suffix[m].insert(Row{});
        for (int j = m - 1; j >= 0; --j) {
            for (const Row& a : terms[j])
                for (const Row& b : suffix[j+1]) suffix[j].insert(a+b);
        }
        if (!suffix[0].contains(target)) return false;
        std::set<Row> need{target};
        for (int j = 0; j < m; ++j) {
            std::set<Row> next, valid;
            for (const Row& u : need) {
                for (const Row& a : terms[j]) {
                    Row v = u - a;
                    if (suffix[j+1].contains(v)) {
                        next.insert(v);
                        valid.insert(a);
                    }
                }
            }
            if (valid.size() != terms[j].size()) {
                auto& g = links[indices[j]];
                std::erase_if(g.choices, [&](const Option& o) {
                    return !valid.contains(value(g, e, x, o));
                });
                queue.insert(g.left);
                queue.insert(g.right);
            }
            need.swap(next);
        }
        return true;
    }

public:
    bool feasible(const Table& t, const std::array<int,21>& position) {
        static const Catalog catalog;
        auto margins = [&](int e, int h) {
            Margins m{};
            for (int x = 0; x < 4; ++x) {
                m[x] = e == h ? 2 : 1-overlap(e,h);
                if (position[h] >= 0) m[x] -= t[e][x][position[h]];
            }
            return m;
        };
        for (int e = 0; e < 21; ++e) {
            for (unsigned m = 1; m < 16; ++m)
                subset[e][m] = subset[e][m & (m-1)] + t[e][std::countr_zero(m)];
            queue.insert(e);
            for (int h = e; h < 21; ++h) {
                if (e == h) {
                    auto it = catalog.local.find(margins(e,e));
                    if (it == catalog.local.end()) return false;
                    incident[e].push_back(int(links.size()));
                    links.push_back({e,e,it->second});
                } else {
                    auto a = margins(e,h), b = margins(h,e);
                    if (a == Margins{} && b == Margins{}) continue;
                    auto it = catalog.cross.find({a,b});
                    if (it == catalog.cross.end()) return false;
                    incident[e].push_back(int(links.size()));
                    incident[h].push_back(int(links.size()));
                    links.push_back({e,h,it->second});
                }
            }
        }
        return recheck(t);
    }

    bool recheck(const Table& t) {
        while (!queue.empty()) {
            int e = *queue.begin();
            queue.erase(queue.begin());
            for (int x = 0; x < 4; ++x) {
                Row target = t[e][x];
                for (int& val : target) val *= -4;
                if (!filter(e, x, target)) return false;
            }
        }
        return true;
    }

    // Defined in endpoints.hpp for the separate eleven-grid test.
    enum class Result { endpoint, split, block, recheck, survives };
    Result endpoint_test(const Table& t);

    bool has_missing_pair() const {
        for (int e = 0; e < 21; ++e) {
            for (int i = 0; i < 4; ++i) for (int j = 0; j < i; ++j) {
                bool found = false;
                for (int l : incident[e]) {
                    const Link& g = links[l];
                    for (const auto& o : g.choices) {
                        const auto& adj = o[g.side(e)];
                        if ((adj[i] & adj[j]) || (g.other(e) == e && ((adj[i] >> j) & 1u)))
                            found = true;
                    }
                }
                if (!found) {
                    std::cout << "No possible edge or common corner in group "
                              << pairs[e][0] << pairs[e][1] << " for " << j << ' ' << i << '\n';
                    return true;
                }
            }
        }
        return false;
    }
};
}  // namespace grids
