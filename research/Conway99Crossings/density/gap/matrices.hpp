#pragma once
// The twelve non-edge groups at a nine-grid point, and all symmetric
// integer first moments with the seven required zero sums in every row.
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

namespace corners {
constexpr int n = 7, width = 12;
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
};

using Gram = std::array<Row,width>;

template<class Consumer>
class Matrices {
    using State = std::array<Domain,width>;
    const Shape& d;
    Consumer& consume;
    std::array<std::vector<Row>,width> rows;
    std::array<Row,width> gram{};
    std::uint64_t count = 0;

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
            consume(gram);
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
    Matrices(const Shape& shape, Consumer& visit) : d(shape), consume(visit) {}

    std::uint64_t run() {
        State initial;
        for (int i = 0; i < width; ++i) {
            make_rows(i);
            if (rows[i].empty()) throw std::logic_error("empty initial domain");
            for (const Row& r : rows[i]) initial[i].push_back(&r);
        }
        enumerate(initial,0);
        return count;
    }
};
} // namespace corners
