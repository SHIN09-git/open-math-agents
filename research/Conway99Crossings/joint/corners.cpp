// Test a prescribed first moment and deficit table. Every accepted
// pattern has four rows and a fixed sum. No numerical tolerances or caps.
#define CONWAY_JOINT
#include "../density/layers.hpp"
#include <cstdint>
#include <fstream>
#include <sstream>

namespace {
using namespace grids;
std::ofstream witness, residual;
int case_number;
using Gram = std::array<Row,width>;
using Values = std::array<int,width*width>;
struct Entry {
    Block rows;
    Values squares{};
};
using Choices = std::array<std::vector<const Entry*>,21>;
struct Counts {
    std::uint64_t nodes = 0, complete = 0, individual = 0, open = 0;
};

void require(bool ok, const char* reason) {
    if (!ok) throw std::logic_error(reason);
}

Edges missing(const std::string& word) {
    require(word.size() == 42,"deficit word length");
    Edges f;
    for (int e = 0; e < 21; ++e) {
        if (word.substr(2*e,2) == "--") continue;
        for (int j = 0; j < 2; ++j)
            require('0' <= word[2*e+j] && word[2*e+j] <= '2',"deficit");
        require(word[2*e]+word[2*e+1] >= 2*'0'+2,"deficit sum");
        f.push_back(e);
    }
    require(12 <= f.size() && f.size() <= 14,"expected seven to nine grids");
    return f;
}

// Squared lengths of the individual columns and all their sums and differences.
Values lengths(const Gram& g) {
    Values v{};
    int n = 0;
    for (int i = 0; i < width; ++i) {
        v[n++] = g[i][i];
        for (int j = i+1; j < width; ++j) {
            int a = g[i][i]+g[j][j];
            v[n++] = a+2*g[i][j];
            v[n++] = a-2*g[i][j];
        }
    }
    require(n == int(v.size()),"moment size");
    return v;
}

class Search : public CornerRows {
    Counts counts;
    int t[7][7]{}, independent[21]{};
    std::array<int,4> internal[21]{};
    std::array<std::vector<Entry>,21> candidates;
    Values goal{};
    void second() override { throw std::logic_error("unexpected first-moment search"); }

    // Bits 1 and 2 record an internal edge preserving the first or the
    // second endpoint. Bit 4 records an internal diagonal.
    bool fits(int e, const Row& r, int bits) const {
        if (pos[e] < 0) return true;
        if (2-r[pos[e]] != std::popcount(unsigned(bits))) return false;
        for (int side = 0; side <= 1; ++side) {
            int i = pairs[e][side];
            int mate = !(bits & (1 << side));
            int across = !(bits & (4 | (1 << (1-side))));
            for (int b = 0; b < size; ++b) {
                if (f[b] == e || !r[b]) continue;
                auto [j,k] = pairs[f[b]];
                if (i != j && i != k) continue;
                int h = j+k-i;
                if (!t[i][h]) mate += r[b];
                if (!t[h][i]) across += r[b];
            }
            if (mate < 0 || across < 0) return false;
        }
        return true;
    }

    bool allow_row(int e, const Row& r) const override {
        int a = pos[e];
        for (int b = 0; b < size; ++b) {
            int h = f[b];
            if (!overlap(e,h)) {
                int edges = 4-(a < 0 ? 0 : gram[a][b]);
                if (1-r[b] > std::min(edges,independent[h])) return false;
            } else if (a >= 0 && e != h && r[b] < gram[a][b]) {
                return false;
            }
            for (int c = 0; c < b; ++c) if (gram[b][b] == gram[c][c]) {
                if (gram[b][c] == gram[b][b] && r[b] != r[c]) return false;
                if (gram[b][c] == -gram[b][b] && r[b] != -r[c]) return false;
            }
        }
        for (int code : internal[e]) if (fits(e,r,code)) return true;
        return false;
    }

    // For each incident base, an unordered list of four pairs of group
    // indices. A pair gives the two neighbours among corners on that base.
    using Quad = std::array<int,4>;
    std::set<Quad> signatures[width][2];

    int code(const Row& r, int i, int a) const {
        std::array<int,2> ids{};
        int n = 0;
        for (int b = 0; b < size; ++b) if (pairs[f[b]][0] == i || pairs[f[b]][1] == i) {
            int count = (b == a ? 2 : 0) - r[b];
            for (int k = 0; k < count; ++k) ids.at(n++) = b;
        }
        require(n == 2,"two neighbours on an incident base");
        return width*ids[0]+ids[1];
    }

    void read_signatures(std::istream& in) {
        for (int i = 0; i < 7; ++i) for (int a = 0; a < size; ++a) {
            auto [u,v] = pairs[f[a]];
            if (i != u && i != v) continue;
            int count;
            require(bool(in >> count) && count > 0,"signature count");
            auto& pool = signatures[a][i == v];
            for (int k = 0; k < count; ++k) {
                Quad sig;
                for (int& x : sig) {
                    int b,c;
                    require(bool(in >> b >> c) && 0 <= b && b <= c && c < size,"group ids");
                    x = width*b+c;
                }
                std::sort(sig.begin(),sig.end());
                require(pool.insert(sig).second,"repeated signature");
            }
        }
    }

    bool occupies(int e, const Block& block) const {
        if (pos[e] < 0) return true;
        for (int h : {0,1}) {
            Quad sig;
            for (int j = 0; j < 4; ++j) sig[j] = code(block[j],pairs[e][h],pos[e]);
            std::sort(sig.begin(),sig.end());
            if (!signatures[pos[e]][h].contains(sig)) return false;
        }
        std::array<int,4> order{0,1,2,3};
        do {
            bool good = true;
            for (int j = 0; j < 4; ++j)
                if (!fits(e,block[order[j]],internal[e][j])) good = false;
            if (good) return true;
        } while (std::next_permutation(order.begin(),order.end()));
        return false;
    }

    void prepare(int e) {
        if (pos[e] < 0) return;
        auto [i,j] = pairs[e];
        int x = 2-t[j][i], y = 2-t[i][j];
        int diag = gram[pos[e]][pos[e]];
        require(4 <= diag && diag <= 8 && !(diag%2),"diagonal");
        int total = 4-diag/2, z = total-x-y;
        require(z >= 0 && (!z || z == total),"internal edges");
        // Only edges along a row or column already have a common endpoint.
        independent[e] = 4-x-y+(x == 1 && y == 1);
        for (int k = 0; k < 4; ++k) {
            int diagonal = (k == 0 || k == 3) ? z > 0 : z > 1;
            internal[e][k] = (k/2 < x) + 2*(k%2 < y) + 4*diagonal;
        }
    }

    // Pair sums give every sorted quadruple with the required group sum.
    void blocks(int e) {
        Row desired = pos[e] < 0 ? Row{} : gram[pos[e]];
        auto rows = enumerate(e);
        std::map<Row,std::vector<std::pair<int,int>>> sums;
        for (int j = 0; j < int(rows.size()); ++j)
            for (int i = 0; i <= j; ++i)
                sums[rows[i]+rows[j]].emplace_back(i,j);
        for (const auto& [u,left] : sums) {
            auto right = sums.find(desired-u);
            if (right == sums.end()) continue;
            for (auto [i,j] : left) for (auto [k,l] : right->second) if (j <= k) {
                Block b{rows[i],rows[j],rows[k],rows[l]};
                if (!occupies(e,b)) continue;
                Gram g{};
                for (const Row& r : b)
                    for (int x = 0; x < size; ++x)
                        for (int y = x; y < size; ++y) g[x][y] += r[x]*r[y];
                candidates[e].push_back({b,lengths(g)});
            }
        }
    }

    void write_table(std::ofstream& out) const {
        out << case_number << ' ';
        for (const Block& block : current)
            for (const Row& row : block)
                for (int j = 0; j < size; ++j) out << char('4'+row[j]);
        out << '\n';
    }

    // For each all-zero grid group, count nonconstant blocks in a column
    // among the ten disjoint groups. Exactly one contradicts the matchings.
    bool one_varying_group() const {
        for (int a = 0; a < 21; ++a) if (pos[a] < 0) {
            bool zero = true;
            for (const Row& row : current[a]) if (row != Row{}) zero = false;
            if (!zero) continue;
            for (int j = 0; j < size; ++j) {
                int varying = 0;
                for (int b = 0; b < 21 && varying < 2; ++b) if (!overlap(a,b)) {
                    for (int k = 1; k < 4; ++k) if (current[b][k][j] != current[b][0][j]) {
                        ++varying;
                        break;
                    }
                }
                if (varying == 1) return true;
            }
        }
        return false;
    }

    bool search(Choices& domains) {
        ++counts.nodes;
        int next;
        for (;;) {
            std::array<Values,21> low, high;
            Values a{},b{};
            for (int i = 0; i < 21; ++i) {
                low[i] = high[i] = domains[i][0]->squares;
                for (const Entry* q : domains[i]) {
                    for (int k = 0; k < width*width; ++k) {
                        low[i][k] = std::min(low[i][k],q->squares[k]);
                        high[i][k] = std::max(high[i][k],q->squares[k]);
                    }
                }
                for (int k = 0; k < width*width; ++k) {
                    a[k] += low[i][k];
                    b[k] += high[i][k];
                }
            }
            for (int k = 0; k < width*width; ++k)
                if (goal[k] < a[k] || goal[k] > b[k]) return false;
            bool changed = false;
            next = -1;
            for (int i = 0; i < 21; ++i) if (domains[i].size() > 1) {
                for (int k = 0; k < width*width; ++k) {
                    int ceiling = low[i][k]+goal[k]-a[k];
                    low[i][k] = high[i][k]+goal[k]-b[k];
                    high[i][k] = ceiling;
                }
                auto removed = std::erase_if(domains[i], [&](const Entry* q) {
                    for (int k = 0; k < width*width; ++k)
                        if (q->squares[k] > high[i][k] || q->squares[k] < low[i][k]) return true;
                    return false;
                });
                if (domains[i].empty()) return false;
                if (removed) changed = true;
                if (domains[i].size() > 1 &&
                    (next < 0 || domains[i].size() < domains[next].size())) next = i;
            }
            if (!changed) break;
        }
        if (next >= 0) {
            for (const Entry* p : domains[next]) {
                Choices trial = domains;
                trial[next] = {p};
                if (search(trial)) return true;
            }
            return false;
        }
        ++counts.complete;
        for (int i = 0; i < 21; ++i) current[i] = domains[i][0]->rows;
        if (residual.is_open() && !one_varying_group()) write_table(residual);
        if (!Individual<true>(current,pos).feasible()) return false;
        ++counts.individual;
        if (witness.is_open()) write_table(witness);
        Neighbours blocks;
        return blocks.feasible(current,pos);
    }

public:
    explicit Search(const std::string& word) : CornerRows(missing(word)) {
        for (int e : f) {
            auto [i,j] = pairs[e];
            t[i][j] = word[2*e]-'0';
            t[j][i] = word[2*e+1]-'0';
        }
    }
    Counts run(std::istream& in) {
        for (int a = 0; a < size; ++a) for (int b = a; b < size; ++b) {
            int value;
            require(bool(in >> value) && value >= -12 && value <= 8,"Gram entry");
            gram[a][b] = gram[b][a] = value;
        }
        read_signatures(in);
        in >> std::ws;
        require(in.eof(),"extra Gram data");
        for (int e = 0; e < 21; ++e) prepare(e);
        goal = lengths(gram);
        for (int& x : goal) x *= 7;
        Choices domains;
        for (int e = 0; e < 21; ++e) {
            blocks(e);
            if (candidates[e].empty()) return counts;
            for (const auto& v : candidates[e]) domains[e].push_back(&v);
        }
        counts.open = search(domains);
        return counts;
    }
};
} // namespace

int main(int argc, char** argv) try {
    require(argc >= 1 && argc <= 3,"optional outputs for individual and grid survivors");
    if (argc == 3) {
        residual.exceptions(std::ios::failbit | std::ios::badbit);
        residual.open(argv[2]);
    }
    if (argc >= 2) {
        witness.exceptions(std::ios::failbit | std::ios::badbit);
        witness.open(argv[1]);
    }
    std::string row;
    int total = 0;
    while (std::getline(std::cin,row)) {
        std::istringstream in(row);
        int id;
        std::string word;
        require(bool(in >> id >> word),"point header");
        case_number = total+1;
        Counts c = Search(word).run(in);
        std::cout << id << ' ' << c.nodes << ' ' << c.complete << ' '
                  << c.individual << ' ' << c.open << std::endl;
        require(!c.open,"unresolved corner table");
        ++total;
    }
    if (witness.is_open()) witness.close();
    if (residual.is_open()) residual.close();
    require(total > 0 && std::cin.eof(),"missing data");
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
