// Enforce the number of common neighbours still needed for each pair of
// old vertices. No edges between unused corners are guessed.
#pragma once

#include "forms.hpp"

namespace squares {
using Domain = std::vector<Choice>;
using Domains = std::vector<Domain>;

struct Paths {
    const Board& old;
    Bits mask;
    Paths(const Board& board, int n) : old(board), mask(active(n)) {}

    // Each unused corner x chooses one row. If k rows are needed on a pair,
    // at least k distinct corners must be able to cover it and at most k
    // can be forced. The two equality cases delete incompatible choices.
    bool reduce(Domains& pool) const {
        std::vector<Bits> common(pool.size());
        for (;;) {
            Bits can[size]{}, can2[size]{}, can3[size]{};
            Bits must[size]{}, must2[size]{};
            for (std::size_t i = 0; i < pool.size(); ++i) {
                Bits possible[size]{}, used = 0, all = mask;
                for (const auto& c : pool[i]) {
                    used |= c.row;
                    all &= c.row;
                    for (Bits g = c.row; g; g &= g-1) possible[first(g)] |= c.row;
                }
                common[i] = all;
                for (Bits g = used; g; g &= g-1) {
                    int a = first(g);
                    can3[a] |= possible[a] & can2[a];
                    can2[a] |= possible[a] & can[a];
                    can[a] |= possible[a];
                }
                for (Bits g = all; g; g &= g-1) {
                    int a = first(g);
                    Bits h = all ^ bit(a);
                    if (must2[a] & h) return false;
                    must2[a] |= must[a] & h;
                    must[a] |= h;
                }
            }
            Bits exact[size]{}, full[size]{};
            for (Bits g = mask; g; g &= g-1) {
                int a = first(g);
                Bits need = (mask ^ bit(a)) & ~old.twice[a];
                Bits two = need & ~old.once[a];
                if ((need & ~can[a]) || (two & ~can2[a])) return false;
                if ((must[a] & old.twice[a]) || (must2[a] & old.once[a])) return false;
                exact[a] = (need & ~can2[a]) | (two & ~can3[a]);
                full[a] = (must[a] & old.once[a]) | must2[a];
            }
            bool changed = false;
            for (std::size_t i = 0; i < pool.size(); ++i) {
                auto& domain = pool[i];
                if (domain.size() == 1) continue;
                Bits required = common[i];
                for (const auto& c : domain) for (Bits g = c.row; g; g &= g-1) {
                    int a = first(g);
                    Bits b = exact[a] & c.row;
                    if (b) required |= bit(a) | b;
                }
                auto removed = std::erase_if(domain, [&](const Choice& c) {
                    if (required & ~c.row) return true;
                    for (Bits g = c.row & ~common[i]; g; g &= g-1)
                        if (full[first(g)] & c.row) return true;
                    return false;
                });
                if (domain.empty()) return false;
                if (removed) changed = true;
            }
            if (!changed) return true;
        }
    }
};
} // namespace squares
