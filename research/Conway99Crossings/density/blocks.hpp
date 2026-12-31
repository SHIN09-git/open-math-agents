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
#ifdef CONWAY_JOINT
inline constexpr int width = 14;  // Seven, eight or nine grids through a point.
#else
inline constexpr int width = 12;
#endif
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

// Test one corner at a time before the full block check. The repetition
// test can use just four columns. For ten grids or coverage take every column.
template<bool all_columns = false>
class Individual {
    static constexpr int ncol = all_columns ? width : 4;
    using Vec = std::array<int,ncol>;
    const Table& t;
    const std::array<int,21>& pos;

    static Vec project(const Row& r) {
        if constexpr (all_columns) return r;
        else return {r[0],r[2],r[4],r[5]};
    }
    static Vec add(Vec a, const Vec& b) {
        for (int j=0; j<ncol; ++j) a[j]+=b[j];
        return a;
    }
    static Vec minus(Vec a, const Vec& b) {
        for (int j=0; j<ncol; ++j) a[j]-=b[j];
        return a;
    }
    int demand(int e, int x, int h) const {
        int degree = e==h ? 2 : 1-overlap(e,h);
        return degree - (pos[h]<0 ? 0 : t[e][x][pos[h]]);
    }

    struct List {
        int size=0;
        Vec options[6];   // At most binomial(4,2) subsets of one fixed size.
        Vec low, high;
        void insert(Vec a) {
            for (int j=0; j<size; ++j) if (options[j]==a) return;
            options[size++]=a;
        }
    };

    bool possible(int e, int x) const {
        Vec target=project(t[e][x]);
        for (int& z : target) z*=-4;
        List sums[22];
        int n=0;
        for (int h=0; h<21; ++h) {
            int d=demand(e,x,h);
            if (!d) continue;
            unsigned pool=0;
            for (int j=0; j<4; ++j)
                if ((h!=e || x!=j) && demand(h,j,e)>0) pool|=1u<<j;
            if (d<0 || std::popcount(pool)<d) return false;
            List& list=sums[n];
            list.size=0;
            for (unsigned m=pool; m; m=(m-1)&pool) if (std::popcount(m)==d) {
                Vec a{};
                for (unsigned k=m; k; k&=k-1)
                    a=add(a,project(t[h][std::countr_zero(k)]));
                list.insert(a);
            }
            if (list.size==1) target=minus(target,list.options[0]);
            else ++n;
        }
        sums[n].low=sums[n].high=Vec{};
        for (int k=n-1; k>=0; --k) {
            List& list=sums[k];
            list.low=list.high=list.options[0];
            for (int h=1; h<list.size; ++h) for (int j=0; j<ncol; ++j) {
                list.low[j]=std::min(list.low[j],list.options[h][j]);
                list.high[j]=std::max(list.high[j],list.options[h][j]);
            }
            list.low=add(list.low,sums[k+1].low);
            list.high=add(list.high,sums[k+1].high);
        }
        auto visit=[&](auto&& self, int k, Vec goal)->bool {
            const List& list=sums[k];
            for (int j=0; j<ncol; ++j)
                if (goal[j]<list.low[j] || list.high[j]<goal[j]) return false;
            if (k==n) return true;
            for (int i=0; i<list.size; ++i)
                if (self(self,k+1,minus(goal,list.options[i]))) return true;
            return false;
        };
        return visit(visit,0,target);
    }

public:
    Individual(const Table& a, const std::array<int,21>& p) : t(a), pos(p) {}

    bool feasible() const {
        for (int e : {0,1,7,8,13,14,15,20,16,17,18,19,6,2,3,4,5,9,10,11,12})
            for (int x=0; x<4; ++x) if (!possible(e,x)) return false;
        return true;
    }
};
}  // namespace grids
