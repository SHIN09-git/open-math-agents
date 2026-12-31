// Reject all cases returned by nine.py. Every branch point enumerates
// the full domain. There is no time limit, numerical tolerance or node cap.
#include "../layers.hpp"
#include <cstdint>
#include <limits>
#include <memory>
#include <sstream>

namespace {
using namespace grids;
static_assert(width == 12);
constexpr int size_of_test = width*width;
using TestValues = std::array<int,size_of_test>;
using Gram = std::array<Row,width>;

void verify(bool ok, const char* reason) {
    if (!ok) throw std::logic_error(reason);
}

// The upper triangle of an outer-product sum gives the squared lengths
// of each column, and of the sum and difference of each pair of columns.
TestValues lengths(const Moment& m) {
    TestValues values{};
    int t = 0;
    for (int i = 0; i < width; ++i) {
        int a = i*width-i*(i-1)/2;
        values[t++] = m[a];
        for (int j = i+1; j < width; ++j) {
            int b = j*width-j*(j-1)/2;
            values[t++] = m[a]+m[b]+2*m[a+j-i];
            values[t++] = m[a]+m[b]-2*m[a+j-i];
        }
    }
    verify(t == size_of_test,"wrong dimension");
    return values;
}

struct Item {
    TestValues values;
    const Block* block;
};
using Choices = std::array<std::vector<const Item*>,21>;

struct Stats {
    std::uint64_t cases = 0, complete = 0, with_table = 0, open = 0;
};

// Edges and non-edges are ordered as 01,02,...,06,12,...,56.
Edges missing(const std::string& code) {
    verify(code.size() == 18,"expected nine grids");
    Edges edges;
    std::size_t k = 0;
    for (int e = 0; e < 21; ++e) {
        auto [i,j] = pairs[e];
        if (k < code.size() && code[k]-'0' == i && code[k+1]-'0' == j) k += 2;
        else edges.push_back(e);
    }
    verify(k == code.size() && edges.size() == width,"bad edge list");
    return edges;
}

class Refute : public CornerRows {
    TestValues target{};
    Stats stats;

    void second() override { throw std::logic_error("unexpected first-moment search"); }

    // Refine all domains by independent upper and lower bounds for each
    // squared length. Then branch on a smallest undecided domain.
    bool survives(Choices& choices) {
        int next;
        for (;;) {
            TestValues lo[21], hi[21], lower{}, upper{};
            for (int e = 0; e < 21; ++e) {
                lo[e].fill(std::numeric_limits<int>::max());
                hi[e].fill(0);
                for (const Item* p : choices[e]) {
                    for (int k = 0; k < size_of_test; ++k) {
                        lo[e][k] = std::min(lo[e][k],p->values[k]);
                        hi[e][k] = std::max(hi[e][k],p->values[k]);
                    }
                }
                for (int k = 0; k < size_of_test; ++k) {
                    lower[k] += lo[e][k];
                    upper[k] += hi[e][k];
                }
            }
            for (int k = 0; k < size_of_test; ++k)
                if (target[k] < lower[k] || target[k] > upper[k]) return false;
            bool changed = false;
            next = -1;
            for (int e = 0; e < 21; ++e) if (choices[e].size() > 1) {
                TestValues low, high;
                for (int k = 0; k < size_of_test; ++k) {
                    low[k] = target[k]-upper[k]+hi[e][k];
                    high[k] = target[k]-lower[k]+lo[e][k];
                }
                auto removed = std::erase_if(choices[e], [&](const Item* p) {
                    for (int k = 0; k < size_of_test; ++k)
                        if (p->values[k] < low[k] || p->values[k] > high[k]) return true;
                    return false;
                });
                if (choices[e].empty()) return false;
                if (removed) changed = true;
                if (choices[e].size() > 1 && (next < 0 || choices[e].size() < choices[next].size()))
                    next = e;
            }
            if (!changed) break;
        }
        if (next < 0) {
            ++stats.complete;
            for (int e = 0; e < 21; ++e) current[e] = *choices[e][0]->block;
            return Individual<true>(current,pos).feasible();
        }
        for (const Item* p : choices[next]) {
            Choices trial = choices;
            trial[next] = {p};
            if (survives(trial)) return true;
        }
        return false;
    }

    bool decide(const Gram& g, const std::string& word) {
        Moment m{};
        int posn = 0;
        for (int i = 0; i < width; ++i)
            for (int j = i; j < width; ++j) m[posn++] = 7*g[i][j];
        target = lengths(m);
        std::array<std::vector<Item>,21> pool;
        Choices choices;
        for (int e = 0; e < 21; ++e) {
            int a = pos[e];
            auto it = patterns[e].find(a < 0 ? Row{} : g[a]);
            if (it == patterns[e].end()) return false;
            for (const auto& p : it->second) {
                if (a >= 0) {
                    bool meet = word[2*a] == '1' && word[2*a+1] == '1';
                    // A corner of internal degree two has own entry zero.
                    int zeros = 0;
                    for (const Row& x : p.block) if (x[a] == 0) ++zeros;
                    if (zeros != int(meet)) continue;
                }
                pool[e].push_back({lengths(p.moment),&p.block});
            }
            if (pool[e].empty()) return false;
            for (const auto& item : pool[e]) choices[e].push_back(&item);
        }
        return survives(choices);
    }

public:
    explicit Refute(const std::string& code) : CornerRows(missing(code)) {
        for (int e = 0; e < 21; ++e) collect(e);
    }

    void test(std::istream& in) {
        int score;
        std::string word;
        verify(bool(in >> score >> word) && word.size() == 2*width &&
               word.find_first_not_of("012") == std::string::npos,"bad loop vector");
        Gram g{};
        for (int i = 0; i < width; ++i) for (int j = i; j < width; ++j) {
            int x;
            verify(bool(in >> x) && -12 <= x && x <= 8,"invalid first moment");
            g[i][j] = g[j][i] = x;
        }
        in >> std::ws;
        verify(in.eof(),"unused data");
        ++stats.cases;
        auto before = stats.complete;
        if (decide(g,word)) ++stats.open;
        if (before != stats.complete) ++stats.with_table;
    }

    void report(const std::string& code) const {
        std::cout << code << ' ' << stats.cases << ' ' << stats.with_table << ' '
                  << stats.complete << ' ' << stats.open << std::endl;
        verify(!stats.open,"a high score survived");
    }
};
} // namespace

int main() try {
    std::string previous,line;
    std::unique_ptr<Refute> proof;
    while (std::getline(std::cin,line)) {
        std::istringstream in(line);
        std::string code;
        verify(bool(in >> code),"blank input");
        if (code != previous) {
            if (proof) proof->report(previous);
            verify(code > previous,"expected sorted graphs");
            proof = std::make_unique<Refute>(code);
            previous = code;
        }
        proof->test(in);
    }
    verify(std::cin.eof() && bool(proof),"no valid input");
    proof->report(previous);
} catch (const std::exception& e) {
    std::cerr << "ERROR " << e.what() << '\n';
    return 2;
}
