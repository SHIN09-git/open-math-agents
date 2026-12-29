// Use the seven endpoint equations as soon as their six groups are known.
#pragma once
#include "sums.hpp"

namespace nine {
struct Partial {
    // A mixed-radix prefix for an unfinished line. For a finished line,
    // three possible partition bits per group, in the line's local order.
    Count code[7]{};
    unsigned closed = 0;
};

class Balance {
    struct Entry {
        Count key = 0;
        Word result = 0;
    };
    struct Line {
        std::array<int, 6> groups{};
        std::vector<Entry> memo;
        int pos[21]{};
        int last = -1;
    };
    std::array<Line, 7> lines;
    struct Split {
        Word delta[3];
        unsigned valid = 7;
    };
    std::vector<Split> split;
    std::vector<int> digit;
    Count radix[21]{};
    Join& join;

    Word evaluate(const Line& l, const Selection& a) {
        Term choices[6];
        int n = 0;
        Word full = 0, free = 0;
        for (int j = 0; j < 6; j++) {
            auto& s = split[a[l.groups[j]]];
            auto& t = choices[n];
            for (int k = 0; k < 3; k++)
                if (s.valid >> k & 1u) {
                    Word bit = 1u << (3 * j + k);
                    full |= bit;
                    t.put(s.delta[k], bit);
                    // Interchanging the two endpoints reverses all six signs.
                    if (n) t.put(0u - s.delta[k], bit);
                }
            if (!t.n) return 0;
            if (t.n == 1 && t.value[0] == 0) {
                free |= Word(t.label[0]);
                t.n = 0;
            } else
                ++n;
        }
        if (!n) return free;
        Word found = Word(join.supported(0, choices, n, full ^ free));
        return found ? found | free : 0;
    }
    bool extend(int e, int i, const Selection& a, Partial& p) {
        auto& l = lines[i];
        auto rank = p.code[i] * radix[e] + digit[a[e]];
        if (l.last != e) {
            p.code[i] = rank;
            return true;
        }
        auto& cell = l.memo[rank % l.memo.size()];
        if (cell.key != rank + 1) cell = {rank + 1, evaluate(l, a)};
        Word result = cell.result;
        if (!result) return false;
        for (int j = 0; j < 6; j++) {
            int h = l.groups[j];
            int other = pairs[h][0] + pairs[h][1] - i;
            if (!(p.closed >> other & 1u)) continue;
            Word u = result >> (3 * j);
            Word v = Word(p.code[other]) >> (3 * lines[other].pos[h]);
            // The same 2+2 partition cannot be used on both lines.
            if (std::popcount((u | v) & 7u) < 2) return false;
        }
        p.code[i] = result;
        p.closed |= 1u << i;
        return true;
    }

  public:
    Balance(const Domains& opts, const Data& data, const Selection& order, const Selection& pos,
            Join& sums)
        : split(data.size()), digit(data.size()), join(sums) {
        for (int e = 0; e < 21; e++) {
            radix[e] = opts[e].size();
            int t = 0;
            for (int id : opts[e]) {
                digit[id] = t++;
                auto& c = data[id];
                auto& s = split[id];
                // Use the pair containing corner zero to label a partition.
                for (int k = 0; k < 3; k++) {
                    unsigned m = 1u | (2u << k);
                    s.delta[k] = c.sum[m] - c.sum[15 ^ m];
                    if (pos[e] < 0) continue;
                    // If there are two incident edges, the centre and the
                    // isolated corner are diagonally opposite in the 2 by 2 square.
                    int type[2]{};
                    for (int j = 0; j < 4; j++) type[(m >> j) & 1u] |= 1 << (*c.rows)[j][pos[e]];
                    if (type[0] == 5 || type[1] == 5) s.valid &= ~(1u << k);
                }
            }
        }
        for (int i = 0; i < 7; i++) {
            auto& l = lines[i];
            int n = 0;
            Count space = 1;
            for (int e : order)
                if (pairs[e][0] == i || pairs[e][1] == i) {
                    if (!radix[e] || space > std::numeric_limits<Count>::max() / radix[e])
                        throw std::overflow_error("line index");
                    space *= radix[e];
                    l.pos[e] = n;
                    l.groups[n++] = e;
                    l.last = e;
                }
            if (n != 6) throw std::logic_error("line length");
            // Collisions only evict entries. Reuse requires the complete key.
            l.memo.resize(std::min<Count>(space, 131071));
        }
    }
    bool append(int e, const Selection& a, Partial& p) {
        auto [u, v] = pairs[e];
        return extend(e, u, a, p) && extend(e, v, a, p);
    }
};
} // namespace nine
