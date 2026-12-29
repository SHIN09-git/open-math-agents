// Four common-neighbour counts at a time. In each test the left vertex
// is fixed and the right vertices range over one four-corner group.
#pragma once
#include "adjacency.hpp"

namespace nine {
struct Blocks::PairTest {
    Blocks& graph;
    struct Part {
        Ref a, b;
        struct Witness {
            int matrix, mask;
            unsigned value;
        };
        std::vector<Witness> witnesses;
        std::vector<unsigned> values;
    };
    struct Set {
        bool seen[4096]{};
        std::vector<unsigned> sums;
        void add(unsigned v) {
            if (!seen[v]) {
                seen[v] = true;
                sums.push_back(v);
            }
        }
    };
    // A vector is stored in four octal digits. A partial sum and a new
    // summand have digits <= 2, so adding them never produces a carry.
    static bool within(unsigned z) { return ((06666u - z) & 04444u) == 04444u; }
    static bool target(int e, int h, unsigned z) {
        int total = 0, ones = 0;
        for (int j = 0; j < 4; j++) {
            int t = z & 7;
            z >>= 3;
            total += t;
            ones += int(t == 1);
        }
        // In the same group ignore the diagonal. The other three
        // targets are 1,1,2 in some order. With one shared line the
        // targets are 1,1,2,2. Otherwise all four are 2.
        if (e == h) return total == 4 && ones == 2;
        if (overlap(e, h)) return total == 6 && ones == 2;
        return total == 8;
    }

    bool test(int vertex, int h, bool& changed) {
        int e = vertex / 4, x = vertex % 4;
        std::vector<Part> terms;
        for (int f = 0; f < 21; f++) {
            Ref a = graph.row(vertex, f), b = graph.row(4 * h, f);
            // B_ef B_hf^t, with the direct edge added at f=e.
            unsigned avail = graph.domain(a);
            if (b.index < 0 || (avail == 1 && f != e)) continue;
            auto& link = graph.links[b.index];
            auto& t = terms.emplace_back();
            t.a = a;
            t.b = b;
            for (int i = 0; i < link.n; i++) {
                auto k = link.active[i];
                auto& r = link.family->matrices[k];
                unsigned masks = e == h ? 1u << r[a.slot] : avail;
                for (unsigned m = masks; m; m &= m - 1) {
                    int u = std::countr_zero(m);
                    unsigned z = 0;
                    bool ok = true;
                    for (int j = 0; j < 4; j++) {
                        if (e == h && x == j) continue;
                        int v = r[b.slot + j];
                        int c = std::popcount(unsigned(u & v)) + int(f == e && ((v >> x) & 1));
                        if (c > 2) {
                            ok = false;
                            break;
                        }
                        z += unsigned(c) << (3 * j);
                    }
                    if (ok) {
                        t.values.push_back(z);
                        t.witnesses.push_back({k, u, z});
                    }
                }
            }
            if (t.values.empty()) return false;
            std::sort(t.values.begin(), t.values.end());
            t.values.erase(std::unique(t.values.begin(), t.values.end()), t.values.end());
        }
        // Treat repeated occurrences of a block in distinct summands
        // independently. This relaxation can only enlarge the support.
        std::vector<Set> prefix(terms.size() + 1);
        prefix[0].add(0);
        for (int i = 0; i < int(terms.size()); i++) {
            for (unsigned a : prefix[i].sums)
                for (unsigned b : terms[i].values)
                    if (within(a + b)) prefix[i + 1].add(a + b);
            if (prefix[i + 1].sums.empty()) return false;
        }
        Set can;
        for (unsigned v : prefix.back().sums)
            if (target(e, h, v)) can.add(v);
        if (can.sums.empty()) return false;
        for (int i = int(terms.size()) - 1; i >= 0; i--) {
            auto& t = terms[i];
            Set next;
            bool useful[4096]{}, keep[96]{};
            for (unsigned a : prefix[i].sums)
                for (unsigned b : t.values)
                    if (can.seen[a + b]) {
                        useful[b] = true;
                        next.add(a);
                    }
            unsigned good = 0;
            for (auto [index, mask, v] : t.witnesses)
                if (useful[v]) {
                    good |= 1u << mask;
                    keep[index] = true;
                }
            if (!graph.keep(t.b.index, [&](int k, const Masks&) { return keep[k]; }, changed))
                return false;
            if (!graph.restrict_mask(t.a, good, changed)) return false;
            can = std::move(next);
        }
        return true;
    }
};

inline bool Blocks::common(int depth) {
    bool changed = true;
    PairTest check{*this};
    while (changed) {
        changed = false;
        for (int v = 0; v < 84; v++)
            for (int h = 0; h < 21; h++)
                if (!check.test(v, h, changed)) return false;
        if (!propagate()) return false;
    }
    if (!depth) return true;
    // To disprove a table it suffices to find ONE block for which every
    // remaining matrix leads to a contradiction. A search limit produces
    // a survivor and never counts as a contradiction.
    std::vector<std::pair<int, int>> choices;
    for (int i = 0; i < int(links.size()); i++)
        if (links[i].n >= 2) choices.emplace_back(links[i].n, i);
    std::sort(choices.begin(), choices.end());
    const auto saved = links;
    int tries = 0;
    for (auto [n, i] : choices) {
        if (++tries > (depth > 1 ? 1 : 12)) break;
        bool possible = false;
        for (int j = 0; j < n; j++) {
            links = saved;
            pending = 0;
            queued.fill(false);
            int forced = links[i].active[j];
            if (!keep(i, [&](int k, const Masks&) { return k == forced; }, changed))
                throw std::logic_error("empty branch");
            if (propagate() && common(depth - 1)) {
                possible = true;
                break;
            }
        }
        if (!possible) return false;
    }
    return true;
}
} // namespace nine
