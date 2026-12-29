// Endpoint checks for the eleven-grid boundary case.
#pragma once
#include "blocks.hpp"

namespace grids {
namespace endpoint {
using Pick = std::array<unsigned,21>; // One two-bit mask in each of six groups.
inline constexpr unsigned masks[] = {3,5,6,9,10,12};

inline bool on(int e, int i) {
    return pairs[e][0] == i || pairs[e][1] == i;
}

inline Margins count(const Matrix& a, unsigned mask) {
    Margins out{};
    for (int j = 0; j < 4; ++j) out[j] = std::popcount(a[j] & mask);
    return out;
}

// In a fixed group of four corners, each of the six blocks of an axis
// contributes a four-vector of counts. Absent blocks are identically zero.
struct Term {
    int link, h, side;
    std::array<std::set<Margins>,16> possible, used;

    Term(int l, int e, const Link& g) : link(l), h(g.other(e)), side(g.side(e)) {
        for (unsigned m : masks)
            for (const auto& ab : g.choices) possible[m].insert(count(ab[side],m));
    }
};

struct Equation {
    std::vector<Term> terms;
    Margins target;

    Equation(int e, int i, const std::vector<int>& incident, const std::vector<Link>& links) {
        target.fill(2 - int(on(e,i)));
        for (int l : incident) {
            const Link& g = links[l];
            if (on(g.other(e),i)) terms.emplace_back(l,e,g);
        }
    }

    // Try the six summands directly. In marking mode collect all values
    // that participate in a successful sum, on both sides of every split.
    bool solve(const Pick& p, bool mark) {
        auto visit = [&](auto&& self, unsigned j, const Margins& need) -> bool {
            if (j == terms.size()) return need == Margins{};
            auto& t = terms[j];
            const unsigned mask = p[t.h];
            bool found = false;
            for (const auto& v : t.possible[mask]) {
                Margins rem{};
                bool valid = true;
                for (int k = 0; k < 4; ++k) {
                    rem[k] = need[k] - v[k];
                    if (rem[k] < 0) valid = false;
                }
                if (!valid || !self(self,j+1,rem)) continue;
                if (!mark) return true;
                t.used[mask].insert(v);
                found = true;
            }
            return found;
        };
        return visit(visit,0,target);
    }

    bool restrict_choices(std::vector<Link>& links) const {
        for (const Term& t : terms) {
            auto& options = links[t.link].choices;
            std::erase_if(options, [&](const Option& ab) {
                for (unsigned m : masks)
                    if (t.used[m].contains(count(ab[t.side],m))) return false;
                return true;
            });
            if (options.empty()) return false;
        }
        return true;
    }
};
} // namespace endpoint

inline Neighbours::Result Neighbours::endpoint_test(const Table& t) {
    using namespace endpoint;
    std::array<std::vector<Pick>,7> choices;
    for (int i = 0; i < 7; ++i) {
        std::vector<int> groups;
        for (int e = 0; e < 21; ++e) if (on(e,i)) groups.push_back(e);
        Pick p{};
        // Both orientations of the endpoint pair are retained here.
        auto choose = [&](auto&& self, unsigned j, const Row& sum) -> void {
            if (j == groups.size()) {
                if (sum == Row{}) choices[i].push_back(p);
                return;
            }
            int h = groups[j];
            for (unsigned m : masks) {
                p[h] = m;
                self(self,j+1,sum + subset[h][m]);
            }
        };
        choose(choose,0,Row{});
        for (int e = 0; e < 21; ++e) {
            Equation eq(e,i,incident[e],links);
            std::erase_if(choices[i],[&](const Pick& q) { return !eq.solve(q,false); });
            if (choices[i].empty()) return Result::endpoint;
        }
    }

    // At group ij the two endpoints, one from each line, must share
    // exactly one of the four corners. Retain only supported choices.
    bool changed = true;
    while (changed) {
        changed = false;
        for (int e = 0; e < 21; ++e) for (int s = 0; s < 2; ++s) {
            auto& left = choices[pairs[e][s]];
            const auto& right = choices[pairs[e][1-s]];
            std::array<bool,16> ok{};
            for (const auto& b : right) for (unsigned m : masks)
                if (std::popcount(m & b[e]) == 1) ok[m] = true;
            auto drop = std::erase_if(left,[&](const Pick& a) { return !ok[a[e]]; });
            if (left.empty()) return Result::split;
            if (drop) changed = true;
        }
    }
    std::cout << "Endpoint choices, both orientations:";
    for (const auto& list : choices) std::cout << ' ' << list.size();
    std::cout << '\n';
    std::array<int,7> order{0,1,2,3,4,5,6};
    std::stable_sort(order.begin(),order.end(),[&](int i,int j) {
        return choices[i].size() < choices[j].size();
    });
    for (int i : order) for (int e = 0; e < 21; ++e) {
        Equation eq(e,i,incident[e],links);
        bool possible = false;
        for (const Pick& p : choices[i]) if (eq.solve(p,true)) possible = true;
        if (!possible || !eq.restrict_choices(links)) return Result::block;
    }

    for (int e = 0; e < 21; ++e) queue.insert(e);
    return recheck(t) ? Result::survives : Result::recheck;
}
} // namespace grids
