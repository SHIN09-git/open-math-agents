// C++20 implementation of the dense point-graph exclusion.
// The density tests assume the four-line theorem. The repetition test is independent.
#include "endpoints.hpp"
#include "opposite.hpp"
#include "layers.hpp"
#include <fstream>
#include <string_view>

namespace grids {
struct Counts {
    int first = 0, gram = 0, tables = 0, blocks = 0;
    int endpoint = 0, recheck = 0, vertex = 0;
};

class Search final : private CornerRows {
    std::array<const std::vector<Pattern>*,21> choices{};
    std::array<Moment,22> low{}, high{};
    Counts& count;
    bool dump, opposite, deep;

    bool allow_block(int e, const Block& block) const override {
        return !opposite || opposite_block(e,block,pos[e]);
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

    void second() override {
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

public:
    Search(const Edges& edges, Counts& tally, bool emit, bool test_repetitions=false,
           bool full=true)
        : CornerRows(edges), count(tally), dump(emit), opposite(test_repetitions), deep(full) {}

    void run() {
        Counts before = count;
        enumerate_first();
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
    const auto fs = census(Test::ten);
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
    for (const auto& f : census(eleven ? Test::eleven : Test::twelve)) {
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
