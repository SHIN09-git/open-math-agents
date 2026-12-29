// All pruning in this file uses necessary scalar consequences of B R = -4 R.
// The sample chooses the order and subset of inequalities, never a subset of solutions.
#pragma once
#include "moments.hpp"

namespace nine {
constexpr int directions = 2 * dim * dim;
struct Scores {
    std::array<short, directions> a{};
    void plus(const Scores& x) {
        for (int t = 0; t < directions; t++) a[t] += x.a[t];
    }
    void include(const Scores& x) {
        for (int t = 0; t < directions; t++) a[t] = std::max(a[t], x.a[t]);
    }
    bool valid() const {
        int sign = 0;
        for (int z : a) sign |= z;
        return sign >= 0;
    }
    static Scores values(const Row& r) {
        Scores v;
        int k = 0;
        auto push = [&](int n) {
            v.a[k++] = short(n);
            v.a[k++] = short(-n);
        };
        for (int i = 0; i < dim; i++) push(r[i]);
        for (int i = 0; i < dim; i++)
            for (int j = 0; j < i; j++) {
                push(r[i] + r[j]);
                push(r[i] - r[j]);
            }
        return v;
    }
};

struct Supports {
    Scores sums[16], own[4];
    Scores best(unsigned masks) const {
        if (!masks) throw std::logic_error("empty support");
        Scores x = sums[std::countr_zero(masks)];
        while ((masks &= masks - 1) != 0) x.include(sums[std::countr_zero(masks)]);
        return x;
    }
    explicit Supports(const Candidate& c) {
        for (int x = 0; x < 4; x++) sums[std::size_t(1) << x] = Scores::values((*c.rows)[x]);
        for (unsigned m = 1; m < 16; m++)
            if (m & (m - 1)) {
                sums[m] = sums[m & (m - 1)];
                sums[m].plus(sums[m ^ (m & (m - 1))]);
            }
        for (int x = 0; x < 4; x++) {
            own[x] = best(c.internal[x]);
            for (int k = 0; k < directions; k++) own[x].a[k] += short(4 * sums[std::size_t(1) << x].a[k]);
        }
    }
};

using Projections = std::vector<Supports>;
inline bool prune(Domains& opts, const Data& data, const Projections& support, bool& changed) {
    for (int e = 0; e < 21; e++) {
        Scores best[21][5];
        bool have[21][5]{};
        for (int h = 0; h < 21; h++)
            if (h != e)
                for (int id : opts[h])
                    for (int k = 1; k <= 4; k++) {
                        unsigned ms = data[id].subsets[e][k];
                        if (!ms) continue;
                        auto val = support[id].best(ms);
                        if (have[h][k])
                            best[h][k].include(val);
                        else
                            best[h][k] = val;
                        have[h][k] = true;
                    }
        auto bad = [&](int id) {
            for (int x = 0; x < 4; x++) {
                Scores s = support[id].own[x];
                for (int h = 0; h < 21; h++)
                    if (h != e) {
                        int k = data[id].demand[x][h];
                        if (!k) continue;
                        if (!have[h][k]) return true;
                        s.plus(best[h][k]);
                    }
                if (!s.valid()) return true;
            }
            return false;
        };
        if (std::erase_if(opts[e], bad)) changed = true;
        if (opts[e].empty()) return false;
    }
    return true;
}

class Cuts {
    static constexpr int pilot = 128, keep = 64;
    struct Cut {
        int group, id, x, k, hits;
        std::array<Count, pilot / 64> fail{};
    };

  public:
    using Budget = std::array<short, keep>;

  private:
    std::vector<Budget> cost, minimum;
    int used = 0;
    // If the specified row is absent, its inequality is vacuous. Give it
    // 128 credit, more than the possible loss 8*12 from the other groups.
    static short charge(const Cut& rule, int h, int id, const Data& data, const Projections& p) {
        int e = rule.group, t = rule.k;
        const auto& c = data[id];
        if (e == h) {
            const Row& value = (*data[rule.id].rows)[rule.x];
            for (int i = 0; i < 4; i++)
                if ((*c.rows)[i] == value) return short(-p[id].own[i].a[t]);
            return -128;
        }
        int k = data[rule.id].demand[rule.x][h];
        if (!k) return 0;
        unsigned domain = c.subsets[e][k];
        int best = -8 * k;
        for (unsigned m = domain; m; m &= m - 1)
            best = std::max<int>(best, p[id].sums[std::countr_zero(m)].a[t]);
        return short(-best);
    }
    static std::vector<Cut> sample(const Paths& paths, const Domains& opts, const Data& data,
                                   const Projections& p) {
        Count n = paths.total();
        std::array<Selection, pilot> example;
        for (int j = 0; j < pilot; j++) {
            Count r = (n / (2 * pilot)) * (2 * j + 1) + (n % (2 * pilot)) * (2 * j + 1) / (2 * pilot);
            example[j] = paths.unrank(r);
        }
        std::vector<Cut> pool;
        for (int e = 0; e < 21; e++) {
            std::map<Row, std::pair<int, int>> unique;
            for (int id : opts[e])
                for (int x = 0; x < 4; x++) unique.emplace((*data[id].rows)[x], std::pair{id, x});
            for (auto& [row, from] : unique) {
                auto [id, x] = from;
                std::array<Cut, directions> cuts{};
                for (int j = 0; j < pilot; j++) {
                    auto& a = example[j];
                    auto& blk = *data[a[e]].rows;
                    int z = int(std::find(blk.begin(), blk.end(), row) - blk.begin());
                    if (z == 4) continue;
                    Scores v = p[a[e]].own[z];
                    for (int h = 0; h < 21; h++)
                        if (h != e) {
                            int k = data[id].demand[x][h];
                            if (!k) continue;
                            unsigned masks = data[a[h]].subsets[e][k];
                            if (masks)
                                v.plus(p[a[h]].best(masks));
                            else
                                for (short& y : v.a) y -= short(8 * k);
                        }
                    for (int k = 0; k < directions; k++)
                        if (v.a[k] < 0) {
                            cuts[k].hits++;
                            cuts[k].fail[j / 64] |= Count(1) << (j % 64);
                        }
                }
                for (int k = 0; k < directions; k++)
                    if (cuts[k].hits) {
                        auto& c = cuts[k];
                        c.group = e;
                        c.id = id;
                        c.x = x;
                        c.k = k;
                        pool.push_back(c);
                    }
            }
        }
        std::stable_sort(pool.begin(), pool.end(),
                         [](const auto& a, const auto& b) { return a.fail < b.fail; });
        pool.erase(std::unique(pool.begin(), pool.end(),
                               [](const auto& a, const auto& b) { return a.fail == b.fail; }),
                   pool.end());
        return pool;
    }

  public:
    Cuts(const Paths& paths, const Domains& opts, const Data& data, const Projections& p,
         bool enabled) {
        if (!enabled || paths.total() < 10000) return;
        auto pool = sample(paths, opts, data, p);
        if (pool.empty()) return;
        cost.resize(data.size());
        std::array<Count, pilot / 64> seen{};
        while (!pool.empty() && used < keep) {
            int best = -1, idx = -1;
            for (int i = 0; i < int(pool.size()); i++) {
                int score = 0;
                for (int j = 0; j < pilot / 64; j++)
                    score += std::popcount(pool[i].fail[j] & ~seen[j]);
                score = score * (pilot + 1) + pool[i].hits;
                if (score > best) {
                    best = score;
                    idx = i;
                }
            }
            if (best <= pilot) {
                seen.fill(0);
                continue;
            }
            auto rule = pool[idx];
            pool[idx] = pool.back();
            pool.pop_back();
            for (int j = 0; j < pilot / 64; j++) seen[j] |= rule.fail[j];
            for (int h = 0; h < 21; h++)
                for (int id : opts[h]) cost[id][used] = charge(rule, h, id, data, p);
            ++used;
        }
        minimum.resize(paths.nodes.size());
        for (int u = 2; u < int(paths.nodes.size()); u++) {
            auto& v = minimum[u];
            v.fill(10000);
            for (int s = paths.nodes[u].head; s != -1; s = paths.edges[s].next) {
                auto& step = paths.edges[s];
                auto& w = minimum[step.to];
                auto& z = cost[step.id];
                for (int j = 0; j < keep; j++) v[j] = std::min(v[j], short(w[j] + z[j]));
            }
        }
    }
    bool active() const { return used > 0; }
    bool extend(const Paths::Step& step, const Budget& remaining, Budget& next) const {
        const auto& c = cost[step.id];
        const auto& w = minimum[step.to];
        int sign = 0;
        for (int j = 0; j < keep; j++) {
            next[j] = short(remaining[j] - c[j]);
            sign |= next[j] - w[j];
        }
        return sign >= 0;
    }
};
} // namespace nine
