// C++20 implementation of the dense point-graph exclusion.
// The density tests assume the four-line theorem. The repetition test is independent.
#include "endpoints.hpp"
#include "opposite.hpp"
#include <fstream>
#include <numeric>
#include <string_view>
#include <string>

namespace grids {
using Edges = std::vector<int>;
using Moment = std::array<int,width*(width+1)/2>; // Upper triangle.

std::string name(const Edges& edges) {
    std::string s;
    for (int e : edges) {
        if (!s.empty()) s += ' ';
        s += char('0' + pairs[e][0]);
        s += char('0' + pairs[e][1]);
    }
    return s;
}

std::vector<Edges> census(bool eleven, bool ten = false) {
    int index[7][7]{};
    for (int k = 0; k < 21; ++k) {
        auto [a,b] = pairs[k];
        index[a][b] = index[b][a] = k;
    }
    std::vector<unsigned> quads;
    for (unsigned s = 0; s < 128; ++s) if (std::popcount(s) == 4) {
        unsigned mask = 0;
        for (int k = 0; k < 21; ++k) {
            auto [a,b] = pairs[k];
            if (((s >> a) & 1u) && ((s >> b) & 1u)) mask |= 1u << k;
        }
        quads.push_back(mask);
    }
    std::vector<Edges> out;
    std::vector<bool> seen(1u << 21);
    int labelled = 0;
    for (unsigned f = 0; f < (1u << 21); ++f) {
        if (ten ? std::popcount(f) != 11 :
            eleven ? std::popcount(f) != 10 : std::popcount(f) > 9) continue;
        if (std::any_of(quads.begin(), quads.end(), [f](unsigned q) {return !(q & f);}))
            continue;
        std::array<int,7> deg{};
        Edges edges;
        for (int k = 0; k < 21; ++k) if ((f >> k) & 1u) {
            edges.push_back(k);
            for (int i : pairs[k]) ++deg[i];
        }
        if (std::count(deg.begin(),deg.end(),1)) continue;
        if ((eleven || ten) && std::count(deg.begin(),deg.end(),0)) continue;
        ++labelled;
        if (seen[f]) continue;
        // Mark every relabelling. Select a representative with sorted degrees
        // and then lexicographically least edge list, to compare the two runs.
        Edges best;
        std::array<int,7> perm{0,1,2,3,4,5,6};
        do {
            unsigned mask = 0;
            std::array<int,7> newdeg{};
            for (int i = 0; i < 7; ++i) newdeg[perm[i]] = deg[i];
            for (int k : edges) {
                auto [i,j] = pairs[k];
                mask |= 1u << index[perm[i]][perm[j]];
            }
            seen[mask] = true;
            if (std::is_sorted(newdeg.begin(),newdeg.end())) {
                Edges candidate;
                for (int k = 0; k < 21; ++k) if ((mask >> k) & 1u) candidate.push_back(k);
                if (best.empty() || candidate < best) best = candidate;
            }
        } while (std::next_permutation(perm.begin(),perm.end()));
        out.push_back(best);
    }
    std::cout << "Labelled graphs: " << labelled << '\n';
    if (labelled != (ten ? 203385 : eleven ? 128100 : 74385)) throw std::logic_error("labelled graph count");
    return out;
}

struct Counts {
    int first = 0, gram = 0, tables = 0, blocks = 0;
    int endpoint = 0, recheck = 0, vertex = 0;
};

struct Pattern {
    Block block;
    Moment moment{};
};

class Search {
    Edges f;
    int size;
    std::array<int,21> pos;
    std::array<std::map<Row,std::vector<Pattern>>,21> patterns;
    std::array<Row,width> gram{};
    std::array<int,21> order;
    std::array<const std::vector<Pattern>*,21> choices{};
    std::array<Moment,22> low{}, high{};
    Table current{};
    Counts& count;
    bool dump, opposite, deep;

    void record(const char* prefix) const {
        std::string line(prefix);
        for (int e : f) {
            line += char('0' + pairs[e][0]);
            line += char('0' + pairs[e][1]);
        }
        line += ' ';
        for (const auto& block : current)
            for (const Row& row : block)
                for (int j = 0; j < size; ++j) line += char('4' + row[j]);
        std::cout << line << '\n';
    }

    // Enumerate directly, closing each of the seven line sums at its last edge.
    std::vector<Row> enumerate(int e) const {
        std::vector<Row> rows;
        Row r{};
        std::array<int,7> sum{}, last{};
        for (int j = 0; j < size; ++j) for (int i : pairs[f[j]]) last[i] = j;
        auto walk = [&](auto&& self, int j) -> void {
            if (j == size) {
                rows.push_back(r);
                return;
            }
            const int h = f[j];
            auto [a,b] = pairs[h];
            int lo = -3, hi = 1;
            if (e == h) lo = 0, hi = 2;
            else if (overlap(e,h)) lo = pos[e] < 0 ? 0 : -4, hi = 0;
            for (int x = lo; x <= hi; ++x) {
                if ((last[a] == j && sum[a] + x) || (last[b] == j && sum[b] + x)) continue;
                sum[a] += x;
                sum[b] += x;
                r[j] = x;
                self(self,j+1);
                sum[a] -= x;
                sum[b] -= x;
            }
        };
        walk(walk,0);
        return rows;
    }

    void collect(int e) {
        auto rows = enumerate(e);
        Block block{};
        auto walk = [&](auto&& self, int j, int start, Row sum) -> void {
            if (j < 4) {
                for (int k = start; k < int(rows.size()); ++k) {
                    block[j] = rows[k];
                    self(self,j+1,k,sum + rows[k]);
                }
                return;
            }
            if (pos[e] < 0) {
                if (sum != Row{}) return;
            } else {
                // Internal degrees are 2 minus the own-column values.
                // With at most two edges, exclude degrees 2000 and 2200
                // (in any order) in addition to odd or excessive totals.
                std::array<int,4> d{};
                for (int a = 0; a < 4; ++a) d[a] = 2 - block[a][pos[e]];
                int total = std::accumulate(d.begin(),d.end(),0);
                if (total > 4 || total % 2 || 2 * *std::max_element(d.begin(),d.end()) > total)
                    return;
                if (total == 4 && std::count(d.begin(),d.end(),2) == 2) return;
            }
            if (opposite && !opposite_block(e,block,pos[e])) return;
            Pattern p{block,{}};
            int k = 0;
            for (int a = 0; a < size; ++a) for (int b = a; b < size; ++b) {
                for (const Row& row : block) p.moment[k] += row[a] * row[b];
                ++k;
            }
            patterns[e][sum].push_back(p);
        };
        walk(walk,0,0,Row{});
    }

    void extend(int j, const Moment& need) {
        if (j == 21) {
            if (need != Moment{}) throw std::logic_error("second moment");
            ++count.tables;
            if (opposite) {
                if (!Individual<>(current,pos).feasible()) return;
                ++count.vertex;
                if (dump) record("V ");
            } else if (dump) record("T ");
            if (size == 11) {
                if (!Individual<true>(current,pos).feasible()) return;
                ++count.vertex;
                if (dump) record("V ");
            }
            Neighbours n;
            if (!n.feasible(current,pos)) return;
            ++count.blocks;
            if (size == 11) throw std::logic_error("surviving ten-grid table");
            if (opposite) throw std::logic_error("check the surviving repetition table");
            if (size == 10) {
                if (dump) record("B ");
                auto result = n.endpoint_test(current);
                if (result == Neighbours::Result::endpoint) ++count.endpoint;
                else if (result == Neighbours::Result::recheck) ++count.recheck;
                else throw std::logic_error("check the endpoint test");
                return;
            }
            record("Final table: ");
            std::cout << "Final rows, columns " << name(f) << '\n';
            for (int e = 0; e < 21; ++e) {
                std::cout << name({e});
                for (const Row& row : current[e]) {
                    std::cout << "   ";
                    for (int k = 0; k < size; ++k) std::cout << ' ' << row[k];
                }
                std::cout << '\n';
            }
            if (!n.has_missing_pair()) throw std::logic_error("surviving table");
            return;
        }
        int e = order[j];
        for (const Pattern& p : *choices[e]) {
            Moment rem{};
            bool fits = true;
            for (int k = 0; k < size*(size+1)/2; ++k) {
                int z = need[k] - p.moment[k];
                if (z < low[j+1][k] || z > high[j+1][k]) {
                    fits = false;
                    break;
                }
                rem[k] = z;
            }
            if (!fits) continue;
            current[e] = p.block;
            extend(j+1,rem);
        }
    }

    void second() {
        ++count.first;
        if (!deep) return;
        for (int e = 0; e < 21; ++e) {
            const Row& row = pos[e] < 0 ? Row{} : gram[pos[e]];
            choices[e] = &patterns[e].at(row);
            order[e] = e;
        }
        std::sort(order.begin(),order.end(),[&](int a, int b) {
            return choices[a]->size() < choices[b]->size();
        });
        for (int j = 20; j >= 0; --j) {
            const auto& options = *choices[order[j]];
            for (int k = 0; k < size*(size+1)/2; ++k) {
                int bot = options.front().moment[k], top = bot;
                for (const Pattern& p : options) {
                    bot = std::min(bot,p.moment[k]);
                    top = std::max(top,p.moment[k]);
                }
                low[j][k] = low[j+1][k] + bot;
                high[j][k] = high[j+1][k] + top;
            }
        }
        Moment need{};
        int k = 0;
        for (int a = 0; a < size; ++a)
            for (int b = a; b < size; ++b) need[k++] = 7 * gram[a][b];
        int before = count.tables;
        extend(0,need);
        if (count.tables != before) ++count.gram;
    }

    using Domains = std::array<std::vector<const Row*>,width>;

    // Choose a remaining row with fewest possibilities. Empty domains mark
    // rows already fixed. Reject newly empty domains before descending.
    void first(const Domains& choices, int left) {
        if (!left) {
            second();
            return;
        }
        int i = -1;
        for (int k = 0; k < size; ++k)
            if (!choices[k].empty() && (i < 0 || choices[k].size() < choices[i].size()))
                i = k;
        if (i < 0) throw std::logic_error("missing first moment");
        Domains next;
        for (const Row* r : choices[i]) {
            bool ok = true;
            for (int j = 0; j < size; ++j) if (j != i && !choices[j].empty()) {
                next[j].clear();
                for (const Row* s : choices[j])
                    if ((*r)[j] == (*s)[i]) next[j].push_back(s);
                if (next[j].empty()) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            gram[i] = *r;
            first(next,left-1);
        }
    }

public:
    Search(const Edges& edges, Counts& tally, bool emit, bool test_repetitions=false,
           bool full=true)
        : f(edges), size(int(f.size())), count(tally), dump(emit),
          opposite(test_repetitions), deep(full) {
        pos.fill(-1);
        for (int j = 0; j < size; ++j) pos[f[j]] = j;
    }

    void run() {
        for (int e = 0; e < 21; ++e) {
            collect(e);
            if (patterns[e].empty()) return;
        }
        Counts before = count;
        Domains start;
        for (int i = 0; i < size; ++i)
            for (const auto& entry : patterns[f[i]]) start[i].push_back(&entry.first);
        first(start,size);
        if (size != 11 && count.tables > before.tables)
            std::cout << "F " << name(f) << " : " << count.first - before.first
                      << " / " << count.gram - before.gram << " / "
                      << count.tables - before.tables << " / "
                      << count.blocks - before.blocks << std::endl;
    }
};

void ten_grids(bool dump) {
    std::ifstream in("ten.txt");
    if (!in) throw std::runtime_error("run from the directory containing ten.txt");
    std::set<std::string> pending;
    for (std::string key; in >> key;) {
        if (!pending.empty() && key <= *pending.rbegin())
            throw std::logic_error("ten.txt must be sorted without duplicates");
        pending.insert(key);
    }
    const auto fs = census(false,true);
    Counts total;
    int chosen = 0, first = 0, isolates = 0, excluded = 0;
    for (const auto& f : fs) {
        auto key = name(f);
        std::erase(key,' ');
        bool deep = pending.erase(key);
        auto before = total;
        Search(f,total,dump,false,deep).run();
        int n = total.first - before.first;
        std::cout << "F " << key << ' ' << n;
        if (deep) {
            ++chosen;
            first += n;
            std::cout << ' ' << total.gram - before.gram << ' '
                      << total.tables - before.tables << ' ' << total.vertex - before.vertex;
        }
        std::cout << std::endl;
        if (deep || !n) ++excluded;
        std::array<int,7> deg{};
        for (int k : f) for (int i : pairs[k]) ++deg[i];
        if (*std::max_element(deg.begin(),deg.end()) == 6) {
            ++isolates;
            if (!deep && n) throw std::logic_error("surviving isolated vertex");
        }
    }
    std::cout << "Representatives / first moments / isolated cases / excluded: "
              << fs.size() << ' ' << total.first << ' ' << isolates << ' ' << excluded << '\n'
              << "Selected / first moments / Gram matrices / tables / vertex / block test: "
              << chosen << ' ' << first << ' ' << total.gram << ' ' << total.tables << ' '
              << total.vertex << ' ' << total.blocks << '\n';
    if (!pending.empty() || fs.size()!=75 || total.first!=69509 || isolates!=5 ||
        chosen!=17 || first!=8731 || total.gram!=414 || total.tables!=2113840 ||
        total.vertex!=652 || total.blocks!=0 || excluded!=30)
        throw std::logic_error("check the ten-grid census");
    std::cout << "No isolated vertex at a ten-grid point without a red line.\n";
}
}  // namespace grids

int main(int argc, char** argv) {
    using namespace grids;
    bool eleven = false, dump = false, opposite = false, ten = false;
    for (int i = 1; i < argc; ++i) {
        std::string_view arg(argv[i]);
        bool unset = !eleven && !opposite && !ten;
        if (arg == "--ten" && unset) ten = true;
        else if (arg == "--eleven" && unset) eleven = true;
        else if (arg == "--opposite" && unset) opposite = true;
        else if (arg == "--tables" && !dump) dump = true;
        else throw std::invalid_argument("usage: ./dense [--ten|--eleven|--opposite] [--tables]");
    }
    if (ten) {
        ten_grids(dump);
        return 0;
    }
    Counts total;
    if (opposite) {
        Search(opposite_edges(),total,dump,true).run();
        std::cout << "First moments / Gram matrices / tables / vertex / block test: "
                  << total.first << ' ' << total.gram << ' ' << total.tables << ' '
                  << total.vertex << ' ' << total.blocks << '\n';
        if (total.first!=187 || total.gram!=81 || total.tables!=2374040 ||
            total.vertex!=2859 || total.blocks!=0)
            throw std::logic_error("check the repetition census");
        std::cout << "Point degrees 2222446 imply at most ten repetitions.\n";
        return 0;
    }
    std::map<int,int> sizes;
    for (const auto& f : census(eleven)) {
        ++sizes[21 - int(f.size())];
        Search(f,total,dump).run();
    }
    for (auto [k,n] : sizes) std::cout << k << " grids: " << n << " graphs\n";
    std::cout << "First moments / Gram matrices / tables / block test: " << total.first
              << ' ' << total.gram << ' ' << total.tables << ' ' << total.blocks << '\n';
    if (eleven) {
        std::cout << "Endpoint test / eigenvector recheck: " << total.endpoint
                  << ' ' << total.recheck << '\n';
        if (sizes != std::map<int,int>{{11,49}} || total.first != 436 ||
            total.gram != 94 || total.tables != 140388 || total.blocks != 38 ||
            total.endpoint != 36 || total.recheck != 2)
            throw std::logic_error("check the eleven-grid census");
        std::cout << "Every point on eleven grids has a line on six grids.\n";
        return 0;
    }
    if (sizes != std::map<int,int>{{12,30},{13,10},{14,3},{15,1}} ||
        total.first != 83 || total.gram != 43 || total.tables != 30670 || total.blocks != 1)
        throw std::logic_error("check the census");
    std::cout << "No point lies in twelve or more grids.\n";
}
