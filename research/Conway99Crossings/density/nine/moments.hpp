// Factor the enumeration of the second moment into a directed acyclic graph.
#pragma once
#include "data.hpp"

namespace nine {
struct Intervals {
    Wide lo[21], hi[21];
    bool reduce(Domains& sets, const Data& data, const Wide& goal, bool& changed) {
        Wide minsum{}, maxsum{};
        for (int e = 0; e < 21; e++) {
            if (sets[e].empty()) return false;
            lo[e] = hi[e] = data[sets[e].front()].moment;
            for (int id : sets[e])
                for (int k = 0; k < bounds; k++) {
                    auto y = data[id].moment[k];
                    lo[e][k] = std::min(lo[e][k], y);
                    hi[e][k] = std::max(hi[e][k], y);
                }
            for (int k = 0; k < bounds; k++) {
                minsum[k] += lo[e][k];
                maxsum[k] += hi[e][k];
            }
        }
        for (int k = 0; k < bounds; k++)
            if (minsum[k] > goal[k] || maxsum[k] < goal[k]) return false;
        for (int e = 0; e < 21; e++)
            if (sets[e].size() > 1) {
                auto drop = [&](int id) {
                    const Wide& a = data[id].moment;
                    for (int k = 0; k < bounds; k++)
                        if (a[k] - lo[e][k] > goal[k] - minsum[k] ||
                            hi[e][k] - a[k] > maxsum[k] - goal[k])
                            return true;
                    return false;
                };
                if (std::erase_if(sets[e], drop)) changed = true;
                if (sets[e].empty()) return false;
            }
        return true;
    }
};

class Paths {
    static constexpr int entries = coordinates * (coordinates + 1) / 2;
    using Key = std::array<signed char, entries>;
    struct Hash {
        std::size_t operator()(const Key& key) const noexcept {
            std::uint64_t h = 0;
            for (auto a : key) h = h * 331 + static_cast<unsigned char>(a);
            return std::size_t(h ^ (h >> 32));
        }
    };
    const Domains& sets;
    const Data& data;
    std::array<int, entries> key_index{};
    std::array<Wide, 22> lower{}, upper{};
    std::array<std::vector<int>, 21> tests;
    std::array<std::unordered_map<Key, int, Hash>, 21> memo;

    int build(int j, const Wide& need) {
        if (j == 21) {
            if (need != Wide{}) throw std::logic_error("wrong terminal sum");
            return 1;
        }
        Key key;
        for (int k = 0; k < entries; k++) {
            auto x = need[key_index[k]];
            if (x < -127 || x > 127) throw std::logic_error("moment key range");
            key[k] = static_cast<signed char>(x);
        }
        auto [it, added] = memo[j].try_emplace(key, 0);
        if (!added) return it->second;
        State ans;
        int e = order[j];
        for (int id : sets[e]) {
            const auto& val = data[id].moment;
            // Constant coordinates in this group preserve both inequalities.
            bool ok = true;
            for (int t : tests[j]) {
                int x = need[t] - val[t];
                if (x < lower[j + 1][t] || x > upper[j + 1][t]) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            Wide next;
            for (int t = 0; t < bounds; t++) next[t] = short(need[t] - val[t]);
            int to = build(j + 1, next);
            if (!to) continue;
            add_count(ans.paths, nodes[to].paths);
            if (edges.size() >= std::numeric_limits<int>::max()) throw std::overflow_error("edges");
            edges.push_back({id, to, ans.head, e});
            ans.head = int(edges.size()) - 1;
        }
        if (ans.paths) {
            if (nodes.size() >= std::numeric_limits<int>::max()) throw std::overflow_error("states");
            nodes.push_back(ans);
            it->second = int(nodes.size()) - 1;
        }
        return it->second;
    }

  public:
    struct State {
        int head = -1;
        Count paths = 0;
    };
    struct Step {
        int id, to, next, group;
    };
    std::vector<Step> edges;
    std::vector<State> nodes;
    Selection order;
    int root;
    Paths(const Domains& opts, const Data& choices, const Projection& proj, const Intervals& range,
          const Wide& target)
        : sets(opts), data(choices) {
        int t = 0;
        for (int i : proj.columns)
            for (int j : proj.columns)
                if (i <= j) key_index[t++] = slot(i, j);
        std::iota(order.begin(), order.end(), 0);
        std::stable_sort(order.begin(), order.end(),
                         [&](int a, int b) { return sets[a].size() < sets[b].size(); });
        for (int j = 20; j >= 0; j--) {
            int e = order[j];
            for (int k = 0; k < bounds; k++) {
                lower[j][k] = short(lower[j + 1][k] + range.lo[e][k]);
                upper[j][k] = short(upper[j + 1][k] + range.hi[e][k]);
                if (range.lo[e][k] != range.hi[e][k]) tests[j].push_back(k);
            }
            auto slack = [&](int k) { return upper[j + 1][k] - lower[j + 1][k]; };
            auto span = [&](int k) { return range.hi[e][k] - range.lo[e][k]; };
            std::sort(tests[j].begin(), tests[j].end(),
                      [&](int a, int b) { return slack(a) * span(b) < slack(b) * span(a); });
        }
        for (int k = 0; k < bounds; k++)
            if (target[k] < lower[0][k] || target[k] > upper[0][k])
                throw std::logic_error("initial interval");
        nodes.push_back({-1, 0});
        nodes.push_back({-1, 1});
        root = build(0, target);
        // Traversal uses only the live states.
        for (auto& x : memo) x.clear();
    }
    Count total() const { return nodes[root].paths; }
    Selection unrank(Count rank) const {
        Selection selected{};
        int u = root;
        for (int e : order) {
            int link = nodes[u].head;
            for (; link != -1; link = edges[link].next) {
                auto& a = edges[link];
                Count n = nodes[a.to].paths;
                if (rank < n) {
                    selected[e] = a.id;
                    u = a.to;
                    break;
                }
                rank -= n;
            }
            if (link == -1) throw std::logic_error("invalid path rank");
        }
        return selected;
    }
};
} // namespace nine
