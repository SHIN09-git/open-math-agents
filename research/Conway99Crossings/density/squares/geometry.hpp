// Local geometry of a point p and an ordered list of grids through p.
// Coordinates 0..35 are corners, 36..49 are endpoints and 50 denotes p.
#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

namespace squares {
using Bits = std::uint64_t;
constexpr int limit = 9, base = 4 * limit, centre = base + 14, size = centre + 1;
constexpr Bits bit(int i) { return Bits{1} << i; }
constexpr int first(Bits m) { return std::countr_zero(m); }
constexpr Bits square(int i) { return Bits{15} << (4 * i); }
constexpr Bits corners = bit(base) - 1;
constexpr Bits active(int t) { return (bit(size) - 1 - corners) | (bit(4*t) - 1); }

struct Pair {
    int a, b;
    Bits labels() const { return bit(a) | bit(b); }
    int operator[](int s) const { return s ? b : a; }
    int endpoint(int s, int x) const { return base + 2*(*this)[s] + ((x >> s) & 1); }
};

struct Pattern {
    int n;
    Pair edges[limit]{};
    Bits free_of[limit]{};    // earlier and later grids disjoint in the line labels
    explicit Pattern(const std::string& code) : n(int(code.size()/2)) {
        if (n < 1 || n > limit || code.size() % 2)
            throw std::invalid_argument("invalid length");
        for (int i = 0; i < n; ++i) {
            Pair e{code[2*i]-'0', code[2*i+1]-'0'};
            if (e.a < 0 || e.b > 6 || e.a >= e.b)
                throw std::invalid_argument("invalid pair");
            edges[i] = e;
            for (int j = 0; j < i; ++j) {
                if (edges[j].labels() == e.labels())
                    throw std::invalid_argument("repeated pair");
                if (!(edges[j].labels() & e.labels())) {
                    free_of[i] |= bit(j);
                    free_of[j] |= bit(i);
                }
            }
        }
    }
};

// The neighbourhood in the old graph of a new, still isolated corner x.
// once and twice record the old y with |N[y] intersect N(x)| >= 1 or >= 2.
struct Choice {
    Bits row = 0, once = 0, twice = 0;
    bool add(int y, Bits neighbours) {
        Bits closed = neighbours | bit(y);
        if (twice & closed) return false;
        twice |= once & closed;
        once |= closed;
        row |= bit(y);
        return true;
    }
    // For adjacent new corners, each will supply a two-step path to the
    // old neighbours of the other. The single shared endpoint is allowed.
    bool compatible(const Choice& y) const {
        return !( (row & y.row & corners) | (twice & y.row) | (row & y.twice) );
    }
};

struct Board {
    // Off the diagonal, once and twice are thresholds for A^2 + A.
    Bits adj[size]{}, once[size]{}, twice[size]{};
    void link(int i, int j) {
        adj[i] |= bit(j);
        adj[j] |= bit(i);
    }
    void start() {
        for (int i = base; i < centre; ++i) {
            link(i, centre);
            link(i, i^1);
        }
        for (int i = base; i <= centre; ++i)
            for (int j = base; j <= centre; ++j) if (i != j) {
                int a = std::popcount(adj[i] & adj[j]) + int((adj[i] >> j) & 1);
                if (a) once[i] |= bit(j);
                if (a == 2) twice[i] |= bit(j);
            }
    }
    void append(Board& next, int t, const Choice* c) const {
        next = *this;
        for (int x = 0; x < 4; ++x) {
            int i = 4*t + x;
            Bits row = c[x].row, sides = c[x^1].row | c[x^2].row;
            Bits others = square(t) ^ bit(i);
            next.adj[i] = row | bit(i^1) | bit(i^2);
            next.once[i] = c[x].once | sides | others;
            // x^1 and x^2 are opposite. Their rows are disjoint.
            next.twice[i] = c[x].twice | (c[x].once & sides) | others;
            for (Bits h = row; h; h &= h-1) {
                int j = first(h);
                next.adj[j] |= bit(i);
                next.twice[j] |= next.once[j] & (row ^ bit(j));
                next.once[j] |= row ^ bit(j);
            }
            for (Bits h = next.once[i] & ~others; h; h &= h-1) next.once[first(h)] |= bit(i);
            for (Bits h = next.twice[i] & ~others; h; h &= h-1) next.twice[first(h)] |= bit(i);
        }
    }
    // Direct check of the incremental masks, also available at every node.
    void audit(int t) const {
        for (int i = 0; i < size; ++i) if (active(t) & bit(i)) {
            if (adj[i] & (~active(t) | bit(i))) throw std::logic_error("vertex mask");
            Bits a = 0, b = 0;
            for (int j = 0; j < size; ++j) if ((active(t) & bit(j)) && i != j) {
                if (bool(adj[i] & bit(j)) != bool(adj[j] & bit(i)))
                    throw std::logic_error("asymmetric edge");
                int x = std::popcount(adj[i] & adj[j]) + int((adj[i] >> j) & 1);
                if (x > 2) throw std::logic_error("excess paths");
                if (x) a |= bit(j);
                if (x == 2) b |= bit(j);
            }
            if (a != once[i] || b != twice[i]) throw std::logic_error("path mask");
        }
    }
};

// Order the old squares once. The order only affects the cost of the search.
struct Plan {
    Pair labels{};
    int count = 0, order[limit]{};
    Plan() = default;
    Plan(const Pattern& p, int t, Pair e) : labels(e) {
        Bits todo = 0, used = 0;
        for (int i = 0; i < t; ++i)
            if (!(p.edges[i].labels() & e.labels())) todo |= bit(i);
        while (todo) {
            int best = -1, score = -1;
            for (Bits h = todo; h; h &= h-1) {
                int j = first(h);
                int s = 4*std::popcount(p.free_of[j] & used)
                        + std::popcount(p.free_of[j] & (bit(t)-1));
                if (s > score) best = j, score = s;
            }
            order[count++] = best;
            todo ^= bit(best);
            used |= bit(best);
        }
    }

    // Exactly one neighbour in each square with disjoint labels. Other old
    // grids already see x on one of the two prescribed endpoints.
    // A null output requests only an existence test.
    bool choices(const Board& b, int x, std::vector<Choice>* out) const {
        if (out) out->clear();
        int a = labels.endpoint(0,x), d = labels.endpoint(1,x);
        Choice seed;
        if ((b.twice[a] & bit(d)) || !seed.add(a,b.adj[a]) || !seed.add(d,b.adj[d]))
            return false;
        auto walk = [&](auto&& self, int r, Choice c, Bits blocked) -> bool {
            if (r == count) {
                if (!out) return true;
                out->push_back(c);
                return false;
            }
            for (Bits u = square(order[r]) & ~blocked; u; u &= u-1) {
                int j = first(u);
                Choice next = c;
                if (next.add(j, b.adj[j]) && self(self, r+1, next, blocked | b.twice[j]))
                    return true;
            }
            return false;
        };
        return walk(walk, 0, seed, b.twice[a] | b.twice[d]) || (out && !out->empty());
    }
};

inline std::vector<Plan> unused(const Pattern& p, int t) {
    std::vector<Plan> plans;
    for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j) {
        Pair e{i,j};
        int k = 0;
        while (k < t && p.edges[k].labels() != e.labels()) ++k;
        if (k == t) plans.emplace_back(p,t,e);
    }
    std::stable_sort(plans.begin(), plans.end(),
        [](const Plan& a, const Plan& b) { return a.count > b.count; });
    return plans;
}
} // namespace squares
