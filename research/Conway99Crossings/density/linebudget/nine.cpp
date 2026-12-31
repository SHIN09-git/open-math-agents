// Compute the same high-scoring cases as nine.py using a direct row
// enumeration and four-regular multigraphs instead of pairs of matchings.
#include "../gap/matrices.hpp"
#include "charges.hpp"
#include <tuple>

namespace {
using namespace corners;
using High = std::tuple<int,std::string,Gram>;
using List = std::vector<High>;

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
    const budget::Charges& data;
    List& output;

    int allowance(int i, const Seven& a) const {
        int k = d.degree[i];
        if (k < 2) return data.rate[k].u*8/3;
        int b = 0;
        for (int x : a) b += x;
        return data.top[k][b][a[d.mark]];
    }

    void record(int score) {
        for (int i = 0; i < n; ++i) if (d.degree[i] >= 2) {
            int sum = 0, marked = 0;
            for (int j = 0; j < n; ++j) if (d.pos[i][j] >= 0) {
                int h = internal[i][j]-loop[i][j]-loop[j][i];
                int f = 100*loop[i][j]+10*loop[j][i]+h;
                sum += f;
                if (j == d.mark) marked = f;
            }
            const auto& fees = data.fee[d.degree[i]];
            auto it = fees.find(1000*sum+marked);
            if (it == fees.end()) return;
            score += it->second-allowance(i,loop[i]);
        }
        if (score <= data.target) return;
        std::string word;
        for (auto [i,j] : d.edge) {
            word += char('0'+loop[i][j]);
            word += char('0'+loop[j][i]);
        }
        output.emplace_back(score,word,g);
    }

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
                self(self,q,r+1,score+m*data.weight(d.degree[i],d.degree[j],d.degree[k],same,
                                                !same && d.pos[j][k] < 0));
                if (same) loops[j] = 0;
                remaining[j] += m;
                remaining[k] += m;
            }
        };
        visit(visit,0,0,0);
        for (const auto& [a,v] : maxima) options[i].push_back({a,v+allowance(i,a)});
        std::sort(options[i].begin(),options[i].end(),
                  [](const Option& a, const Option& b) {return a.weight > b.weight;});
    }

    void combine(int depth, int score) {
        if (depth == n) return record(score);
        int i = order[depth];
        for (const auto& candidate : options[i]) {
            int next = score + candidate.weight;
            if (next + suffix[depth+1] <= data.target) break;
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
    Bound(const Shape& shape, const Gram& gram, const budget::Charges& prices, List& found)
        : d(shape), g(gram), data(prices), output(found) {}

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
        combine(0,-8*data.unit*d.crossings);
    }
};

void calculate(const std::string& code, const budget::Charges& data) {
    const Shape d(code);
    List output;
    auto visit = [&](const Gram& gram) { Bound(d,gram,data,output).run(); };
    auto count = Matrices(d,visit).run();
    std::sort(output.begin(),output.end());
    for (const auto& [value,word,g] : output) {
        std::cout << code << ' ' << value << ' ' << word;
        for (int a = 0; a < width; ++a)
            for (int b = a; b < width; ++b) std::cout << ' ' << g[a][b];
        std::cout << '\n';
    }
    std::cerr << code << ' ' << count << ' ' << output.size() << '\n';
}
} // namespace

int main() try {
    budget::Charges data;
    std::string code;
    int graphs = 0;
    while (std::cin >> code) {
        calculate(code,data);
        ++graphs;
    }
    budget::check(graphs == 10 && std::cin.eof(),"expected ten graphs");
} catch (const std::exception& e) {
    std::cerr << "ERROR " << e.what() << '\n';
    return 2;
}
