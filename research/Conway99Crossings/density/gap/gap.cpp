// C++20. Read one nine-edge graph D on seven labels per line. No data
// tables. All bounds are integers in units of 1/24, including the output.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int n = 7, width = 12, scale = 24;
using Seven = std::array<int,n>;
using Row = std::array<int,width>;
using Domain = std::vector<const Row*>;
using Pair = std::pair<int,int>;

struct Shape {
    std::array<Seven,n> pos{}; // nonnegative for missing pairs, -1 otherwise
    std::array<Pair,width> edge{};
    Seven degree{};
    int mark = -1, crossings = 36;

    explicit Shape(const std::string& code) {
        if (code.size() != 18) throw std::invalid_argument("expected nine edges");
        for (int i = 0; i < n; ++i) pos[i][i] = -1;
        for (int j = 0; j < 18; j += 2) {
            int a = code[j]-'0', b = code[j+1]-'0';
            if (a < 0 || a >= b || b >= n || pos[a][b] < 0)
                throw std::invalid_argument("bad graph edge");
            pos[a][b] = pos[b][a] = -1;
            ++degree[a];
            ++degree[b];
        }
        int t = 0;
        for (int i = 0; i < n; ++i) {
            int d = degree[i];
            if (d > 4 || (!d && mark >= 0)) throw std::invalid_argument("degree");
            if (!d) mark = i;
            crossings -= d*(d-1)/2;
            for (int j = i+1; j < n; ++j) if (pos[i][j] >= 0) {
                edge[t] = {i,j};
                pos[i][j] = pos[j][i] = t++;
            }
        }
        if (mark < 0 || t != width) throw std::invalid_argument("expected one isolate");
    }

    int value(int i, int j, int k) const {
        constexpr int rates[]{0,24,6,24,0};
        int u = rates[degree[i]];
        if (j == k) return 2*u*(1-2*int(j == mark));
        int z = (j == mark) + (k == mark);
        int adjacent = (pos[j][k] < 0);
        int x = std::min(2,degree[j]-adjacent), y = std::min(2,degree[k]-adjacent);
        return std::max({2*scale + u*(1-z), scale*(x+y),
                         scale*(1 + std::min(1,x) + std::min(1,y))})
               - (scale+u/2)*z - (scale/2)*((degree[j]==1) + (degree[k]==1));
    }

    int allowance(int i) const {
        // 8 times the rate divided by 3, and an upper bound on the flag term.
        constexpr int budget[]{0,64,16,64+4,24};
        return budget[degree[i]];
    }

    int adjustment(int i, int a, int b, int h) const {
        // The allowance already included the maximum flag term.
        if (degree[i] == 3 && a == 0 && b == 2 && h == 2) return -12;
        if (degree[i] == 4) return scale*((h == 0) - 2*(h == 4) - 1);
        return 0;
    }
};

// A pair of matchings at a base is relaxed to a degree-four multigraph.
// Keep the largest score for each vector of loop counts.
struct Option {
    Seven loops;
    int weight;
};
using Options = std::vector<Option>;

class Bound {
    const Shape& d;
    const std::array<Row,width>& g;
    Seven internal[n]{}, loop[n]{};
    Options options[n];
    Seven order{};
    int suffix[n+1]{};
    int& best;

    void generate(int i) {
        Seven label{}, remaining{}, loops{};
        int len = 0;
        for (int j = 0; j < n; ++j) if (d.pos[i][j] >= 0) {
            label[len++] = j;
            remaining[j] = 4;
        }
        // Recurse by the first unfinished label, taking all loops first,
        // then each possible multiplicity to the later labels.
        std::map<Seven,int> maxima;
        auto visit = [&](auto&& self, int q, int r, int score) -> void {
            if (q == len) {
                auto [it, fresh] = maxima.emplace(loops,score);
                if (!fresh) it->second = std::max(it->second,score);
                return;
            }
            int j = label[q];
            if (!remaining[j]) {
                self(self,q+1,q+1,score);
                return;
            }
            if (r == len) return;
            int k = label[r];
            bool same = (j == k);
            int cap = same ? internal[i][j] :
                -g[d.pos[i][j]][d.pos[i][k]];
            cap = std::min({cap, remaining[j]/(same ? 2 : 1), remaining[k]});
            for (int m = 0; m <= cap; ++m) {
                remaining[j] -= m;
                remaining[k] -= m;
                if (same) loops[j] = m;
                self(self,q,r+1,score+m*d.value(i,j,k));
                if (same) loops[j] = 0;
                remaining[j] += m;
                remaining[k] += m;
            }
        };
        visit(visit,0,0,d.allowance(i));
        for (const auto& [a,v] : maxima) options[i].push_back({a,v});
        std::sort(options[i].begin(),options[i].end(),
                  [](const Option& a, const Option& b) {return a.weight > b.weight;});
    }

    void combine(int depth, int score) {
        if (depth == n) {
            for (int i = 0; i < n; ++i) {
                int a = 0, b = 0, h = 0;
                for (int j = 0; j < n; ++j) {
                    a += loop[j][i];
                    b += loop[i][j];
                    if (!loop[i][j] && !loop[j][i]) h += internal[i][j];
                }
                score += d.adjustment(i,a,b,h);
            }
            best = std::max(best,score);
            return;
        }
        int i = order[depth];
        for (const auto& candidate : options[i]) {
            int next = score + candidate.weight;
            if (next + suffix[depth+1] <= best) break;
            bool good = true;
            for (int r = 0; r < depth; ++r) {
                int j = order[r], sides = candidate.loops[j]+loop[j][i];
                if (sides && sides != internal[i][j]) good = false;
            }
            if (good) {
                loop[i] = candidate.loops;
                combine(depth+1,next);
            }
        }
    }

public:
    Bound(const Shape& shape, const std::array<Row,width>& gram, int& maximum)
        : d(shape), g(gram), best(maximum) {}

    void run() {
        for (int e = 0; e < width; ++e) {
            auto [i,j] = d.edge[e];
            internal[i][j] = internal[j][i] = (8-g[e][e])/2;
        }
        for (int i = 0; i < n; ++i) {
            order[i] = i;
            generate(i);
            if (options[i].empty()) return;
        }
        std::sort(order.begin(),order.end(),[&](int i, int j) {
            return options[i].size() < options[j].size();
        });
        for (int i = n-1; i >= 0; --i) suffix[i] = suffix[i+1]+options[order[i]][0].weight;
        combine(0,-8*scale*d.crossings);
    }
};

class Matrices {
    using State = std::array<Domain,width>;
    const Shape d;
    std::array<std::vector<Row>,width> rows;
    std::array<Row,width> gram{};
    std::uint64_t count = 0;
    int best = std::numeric_limits<int>::min();

    void make_rows(int e) {
        // Complete the seven sums to zero as each label occurs for the last time.
        Seven last{}, sums{};
        for (int j = 0; j < width; ++j) {
            auto [a,b] = d.edge[j];
            last[a] = last[b] = j;
        }
        Row row{};
        auto [c,f] = d.edge[e];
        auto rec = [&](auto&& self, int j) -> void {
            if (j == width) {
                rows[e].push_back(row);
                return;
            }
            auto [a,b] = d.edge[j];
            bool common = a==c || a==f || b==c || b==f;
            int low = (j==e) ? 4 : common ? -8 : -12;
            int high = (j==e) ? 8 : common ? 0 : 4;
            for (int v = low; v <= high; v += (j==e ? 2 : 1)) {
                if ((last[a]==j && sums[a]+v) || (last[b]==j && sums[b]+v)) continue;
                sums[a] += v;
                sums[b] += v;
                row[j] = v;
                self(self,j+1);
                sums[a] -= v;
                sums[b] -= v;
            }
        };
        rec(rec,0);
    }

    // Assigned rows have an empty domain. All unassigned rows agree
    // with every assigned row on the corresponding symmetric entries.
    void enumerate(const State& choices, int depth) {
        if (depth == width) {
            ++count;
            Bound(d,gram,best).run();
            return;
        }
        int i = -1;
        for (int j = 0; j < width; ++j)
            if (!choices[j].empty() && (i < 0 || choices[j].size() < choices[i].size()))
                i = j;
        if (i == -1) throw std::logic_error("missing row");
        State next;
        for (const Row* r : choices[i]) {
            bool ok = true;
            for (int j = 0; j < width; ++j) if (i != j && !choices[j].empty()) {
                next[j].clear();
                for (const Row* s : choices[j]) if ((*r)[j] == (*s)[i]) next[j].push_back(s);
                if (next[j].empty()) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                gram[i] = *r;
                enumerate(next,depth+1);
            }
        }
    }

public:
    explicit Matrices(const std::string& graph) : d(graph) {}

    bool run(const std::string& code) {
        State initial;
        for (int i = 0; i < width; ++i) {
            make_rows(i);
            if (rows[i].empty()) throw std::logic_error("empty initial domain");
            for (const Row& r : rows[i]) initial[i].push_back(&r);
        }
        enumerate(initial,0);
        if (best == std::numeric_limits<int>::min()) throw std::logic_error("no score");
        std::cout << code << ' ' << count << ' ' << best << std::endl;
        return best <= -7*scale;
    }
};
} // namespace

int main() try {
    std::string code;
    bool good = true, read = false;
    while (std::cin >> code) {
        read = true;
        if (!Matrices(code).run(code)) good = false;
    }
    if (!std::cin.eof() || !read) throw std::runtime_error("no valid input");
    return good ? 0 : 1;
} catch (const std::exception& e) {
    std::cerr << "ERROR " << e.what() << '\n';
    return 2;
}
