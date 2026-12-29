// C++20 check for pointwise coverage. See cover.md.
#include "layers.hpp"
#include <string_view>
#include <unordered_set>

namespace grids {
using Labels = std::array<int,7>;

struct Counts {
    long long first = 0, second = 0, tables = 0, vertex = 0;
};

struct Symmetry {
    Labels labels;
    std::array<int,width> columns;
};

class Cover final : private CornerRows {
    Counts& count;
    const bool dump;
    Labels degree{}, inner{}, side{};
    int index[7][7]{};
    std::vector<Symmetry> sym;
    std::vector<Labels> stabilizer;

    bool allow_row(int e, const Row& r) const override {
        auto [i,j] = pairs[e];
        for (int t = 0; t < 7; ++t) if (degree[t] <= 2) {
            if (t == i || t == j) {
                if (pos[e] >= 0 && r[pos[e]] != 1) return false;
            } else {
                int used = 0;
                for (int h = 0; h < 7; ++h) if (h != t) {
                    int k = pos[index[t][h]];
                    if (k < 0) continue;
                    if (r[k] < -1) return false;
                    if (h == i || h == j) used -= r[k];
                }
                if (pos[e] >= 0 && used > r[pos[e]]) return false;
            }
        }
        return true;
    }

    // Label 0 is a transverse line. Count the internal sides preserving
    // i and j in X_ij. An elbow uses one endpoint of each of its sides.
    bool compatible(int e, const Block& block) const {
        auto [i,j] = pairs[e];
        if (pos[e] < 0 || degree[i] <= 2 || degree[j] <= 2) return true;
        int h = pos[e], edges = 4-gram[h][h]/2;
        int u = pos[index[0][i]], v = pos[index[0][j]];
        int a = 0, b = 0, elbow = 0;
        for (const Row& r : block) {
            if (r[h] == 1) {
                if (u >= 0 && r[u] < 0) ++a;
                if (v >= 0 && r[v] < 0) ++b;
            }
            if (r[h] == 0) ++elbow;
        }
        for (int x = 0; x <= 2; ++x) if (side[i] < 0 || side[i] == x)
            for (int y = 0; y <= 2; ++y) if (side[j] < 0 || side[j] == y) {
                if (x+y != 0 && x+y != edges) continue;
                if ((x == 1 && y == 1) != bool(elbow)) continue;
                if (a <= 2*x-elbow && b <= 2*y-elbow) return true;
            }
        return false;
    }

    // Minimize the upper triangle of the first moment, then side.
    void second() override {
        ++count.first;
        stabilizer.clear();
        for (const auto& [p,pi] : sym) {
            int delta = 0;
            for (int i = 0; i < size && !delta; ++i)
                for (int j = i; j < size && !delta; ++j)
                    delta = gram[pi[i]][pi[j]] - gram[i][j];
            if (delta < 0) return;
            if (!delta) stabilizer.push_back(p);
        }
        assign(0);
    }

    void assign(int t) {
        if (t == 7) {
            for (const Labels& p : stabilizer) {
                Labels other;
                for (int j = 0; j < 7; ++j) other[j] = side[p[j]];
                if (other < side) return;
            }
            search();
        } else if (inner[t] == 2) {
            for (side[t] = 0; side[t] < 3; ++side[t]) assign(t+1);
        } else {
            side[t] = inner[t] == 1 ? 2 : -1;
            assign(t+1);
        }
    }

    static constexpr int triangle = width*(width+1)/2;
    static constexpr int length = triangle + width*(width-1);
    using Values = std::array<short,length>;
    using Key = std::array<short,triangle>;
    struct Hash {
        std::size_t operator()(const Key& k) const {
            std::size_t code = 0;
            for (short x : k) code = code*331u + unsigned(x);
            return code;
        }
    };
    struct Choice {
        Values val;
        const Block* block;
    };
    int length_used = 0;
    int loc[width][width]{};
    std::array<std::vector<Choice>,21> lists;
    std::array<Values,21> lo{}, hi{};
    std::array<Values,22> lower{}, upper{};
    std::array<std::vector<int>,21> vary;
    std::array<std::unordered_set<Key,Hash>,21> dead;

    // In addition to the upper triangle, bound the sums of (r_i +/- r_j)^2.
    Values extend(const Moment& m) const {
        Values v{};
        std::copy(m.begin(),m.end(),v.begin());
        int t = triangle;
        for (int i = 0; i < size; ++i) for (int j = i+1; j < size; ++j) {
            int sum = m[loc[i][i]] + m[loc[j][j]];
            v[t++] = sum + 2*m[loc[i][j]];
            v[t++] = sum - 2*m[loc[i][j]];
        }
        return v;
    }

    bool reduce(const Values& target) {
        bool changed;
        do {
            changed = false;
            Values low{}, high{};
            for (int e = 0; e < 21; ++e) {
                lo[e] = hi[e] = lists[e].front().val;
                for (const Choice& c : lists[e]) for (int t = 0; t < length_used; ++t) {
                    lo[e][t] = std::min(lo[e][t],c.val[t]);
                    hi[e][t] = std::max(hi[e][t],c.val[t]);
                }
                for (int t = 0; t < length_used; ++t) {
                    low[t] += lo[e][t];
                    high[t] += hi[e][t];
                }
            }
            for (int t = 0; t < length_used; ++t)
                if (target[t] < low[t] || target[t] > high[t]) return false;
            for (int e = 0; e < 21; ++e) if (lists[e].size() > 1) {
                auto outside = [&](const Choice& c) {
                    for (int t = 0; t < length_used; ++t)
                        if (low[t]-lo[e][t]+c.val[t] > target[t] ||
                            high[t]-hi[e][t]+c.val[t] < target[t]) return true;
                    return false;
                };
                if (std::erase_if(lists[e],outside)) changed = true;
                if (lists[e].empty()) return false;
            }
        } while (changed);
        return true;
    }

    void visit(int j, const Values& need) {
        if (j == 21) {
            if (need != Values{}) throw std::logic_error("second moment");
            ++count.tables;
            std::string label;
            if (dump) {
                for (int x : side) label += char('1'+x);
                record("T ",label);
            }
            if (!Individual<true>(current,pos).feasible()) return;
            ++count.vertex;
            if (dump) record("V ",label);
            Neighbours n;
            if (n.feasible(current,pos)) throw std::logic_error("surviving table");
            return;
        }
        Key key;
        std::copy_n(need.begin(),triangle,key.begin());
        if (dead[j].contains(key)) return;
        int e = order[j];
        auto before = count.tables;
        for (const Choice& c : lists[e]) {
            bool ok = true;
            // A constant contribution shifts both bounds and need equally.
            for (int t : vary[j]) {
                int z = need[t]-c.val[t];
                if (z < lower[j+1][t] || z > upper[j+1][t]) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            Values rem{};
            for (int t = 0; t < length_used; ++t) rem[t] = need[t]-c.val[t];
            current[e] = *c.block;
            visit(j+1,rem);
        }
        // Only remember states with NO moment completion. A rejected vertex
        // or block test depends on the prefix and must not enter this cache.
        if (count.tables == before) dead[j].insert(key);
    }

    void search() {
        Moment m{};
        int k = 0;
        for (int a = 0; a < size; ++a) for (int b = a; b < size; ++b)
            m[k++] = 7*gram[a][b];
        Values target = extend(m);
        for (int e = 0; e < 21; ++e) {
            lists[e].clear();
            order[e] = e;
            const Row& sum = pos[e] < 0 ? Row{} : gram[pos[e]];
            for (const Pattern& p : patterns[e].at(sum))
                if (compatible(e,p.block)) lists[e].push_back({extend(p.moment),&p.block});
            if (lists[e].empty()) return;
        }
        if (!reduce(target)) return;
        std::sort(order.begin(),order.end(),[&](int a,int b) {
            return lists[a].size() < lists[b].size();
        });
        for (int j = 20; j >= 0; --j) {
            int e = order[j];
            dead[j].clear();
            vary[j].clear();
            for (int t = 0; t < length_used; ++t) {
                lower[j][t] = lower[j+1][t] + lo[e][t];
                upper[j][t] = upper[j+1][t] + hi[e][t];
                if (lo[e][t] != hi[e][t]) vary[j].push_back(t);
            }
            // Check the directions with relatively narrow suffix ranges first.
            std::sort(vary[j].begin(),vary[j].end(),[&](int a,int b) {
                return (upper[j+1][a]-lower[j+1][a])*(hi[e][b]-lo[e][b])
                     < (upper[j+1][b]-lower[j+1][b])*(hi[e][a]-lo[e][a]);
            });
        }
        auto before = count.tables;
        visit(0,target);
        if (count.tables > before) ++count.second;
    }

public:
    Cover(const Edges& edges, Counts& tally, bool emit)
        : CornerRows(edges), count(tally), dump(emit) {
        degree.fill(6);
        for (int e = 0; e < 21; ++e) {
            auto [x,y] = pairs[e];
            index[x][y] = index[y][x] = e;
        }
        for (int e : f) for (int i : pairs[e]) --degree[i];
        if (degree[0] > 2) throw std::logic_error("missing low label");
        for (int e : f) {
            auto [i,j] = pairs[e];
            if (degree[i] >= 3 && degree[j] >= 3) {
                ++inner[i];
                ++inner[j];
            }
        }
        Labels p{0,1,2,3,4,5,6};
        do {
            Symmetry a{p,{}};
            bool valid = true;
            for (int t = 0; t < size; ++t) {
                auto [i,j] = pairs[f[t]];
                a.columns[t] = pos[index[p[i]][p[j]]];
                if (a.columns[t] < 0) {
                    valid = false;
                    break;
                }
            }
            if (valid) sym.push_back(a);
        } while (std::next_permutation(p.begin()+1,p.end()));
        int k = 0;
        for (int i = 0; i < size; ++i) for (int j = i; j < size; ++j) loc[i][j] = k++;
        length_used = triangle + size*(size-1);
    }

    void run() { enumerate_first(); }
};
}  // namespace grids

int main(int argc, char** argv) {
    using namespace grids;
    if (argc > 2 || (argc == 2 && std::string_view(argv[1]) != "--tables"))
        throw std::invalid_argument("usage: ./cover [--tables]");
    Counts total;
    std::map<int,int> sizes;
    for (const Edges& f : census(Test::cover)) {
        ++sizes[21-int(f.size())];
        Counts n;
        Cover(f,n,argc == 2).run();
        total.first += n.first;
        total.second += n.second;
        total.tables += n.tables;
        total.vertex += n.vertex;
        auto key = name(f);
        std::erase(key,' ');
        std::cout << "F " << key << ' ' << n.first << ' ' << n.second << ' '
                  << n.tables << ' ' << n.vertex << std::endl;
    }
    std::cout << "First / second / tables / vertex: " << total.first << ' '
              << total.second << ' ' << total.tables << ' ' << total.vertex << '\n';
    if (sizes != std::map<int,int>{{9,4},{10,17},{11,2}} || total.first != 2619 ||
        total.second != 155 || total.tables != 2962080 || total.vertex != 1331)
        throw std::logic_error("check the cover census");
    std::cout << "Every point belongs to a non-transverse line of degree at most two.\n";
}
