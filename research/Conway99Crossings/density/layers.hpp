// First moments of the 21 groups of four corners. See density/README.md.
#pragma once

#include "blocks.hpp"
#include <numeric>
#include <string>

namespace grids {
using Edges = std::vector<int>;
using Moment = std::array<int,width*(width+1)/2>; // Upper triangle.

inline std::string name(const Edges& edges) {
    std::string s;
    for (int e : edges) {
        if (!s.empty()) s += ' ';
        s += char('0' + pairs[e][0]);
        s += char('0' + pairs[e][1]);
    }
    return s;
}

// Canonicalize F for the density tests, D for the coverage test.
// In both cases return F as a list of indices in pairs.
enum class Test { twelve, eleven, ten, cover };

inline std::vector<Edges> census(Test test) {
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
    const bool cover = test == Test::cover;
    for (unsigned f = 0; f < (1u << 21); ++f) {
        int size = std::popcount(f);
        if (cover && (size < 9 || size > 11)) continue;
        if (test == Test::twelve && size > 9) continue;
        if (test == Test::eleven && size != 10) continue;
        if (test == Test::ten && size != 11) continue;
        unsigned missing = cover ? ~f : f;
        if (std::any_of(quads.begin(), quads.end(), [missing](unsigned q) {return !(q & missing);}))
            continue;
        std::array<int,7> deg{};
        Edges edges;
        for (int k = 0; k < 21; ++k) if ((f >> k) & 1u) {
            edges.push_back(k);
            for (int i : pairs[k]) ++deg[i];
        }
        if (cover) {
            if (std::count(deg.begin(),deg.end(),5)) continue;
            if (size == 11 && !std::count(deg.begin(),deg.end(),6)) continue;
            bool clique = true;
            for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j)
                if (deg[i] <= 2 && deg[j] <= 2 && (missing >> index[i][j] & 1u))
                    clique = false;
            if (!clique) continue;
        } else {
            if (std::count(deg.begin(),deg.end(),1)) continue;
            if (test != Test::twelve && std::count(deg.begin(),deg.end(),0)) continue;
        }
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
        if (cover) {
            Edges complement;
            for (int k = 0; k < 21; ++k)
                if (!std::binary_search(best.begin(),best.end(),k)) complement.push_back(k);
            best.swap(complement);
        }
        out.push_back(best);
    }
    std::cout << "Labelled graphs: " << labelled << '\n';
    int expected = cover ? 33019 : test == Test::ten ? 203385 : test == Test::eleven ? 128100 : 74385;
    if (labelled != expected) throw std::logic_error("labelled graph count");
    return out;
}

struct Pattern {
    Block block;
    Moment moment{};
};

class CornerRows {
protected:
    Edges f;
    int size;
    std::array<int,21> pos;
    std::array<std::map<Row,std::vector<Pattern>>,21> patterns;
    std::array<Row,width> gram{};
    std::array<int,21> order;
    Table current{};

    explicit CornerRows(const Edges& edges) : f(edges), size(int(f.size())) {
        if (size > width) throw std::logic_error("too many columns");
        pos.fill(-1);
        for (int j = 0; j < size; ++j) pos[f[j]] = j;
    }
    ~CornerRows() = default;

    virtual bool allow_row(int, const Row&) const { return true; }
    virtual bool allow_block(int, const Block&) const { return true; }
    virtual void second() = 0;

    void enumerate_first() {
        for (int e = 0; e < 21; ++e) {
            collect(e);
            if (patterns[e].empty()) return;
        }
        Domains start;
        for (int i = 0; i < size; ++i)
            for (const auto& entry : patterns[f[i]]) start[i].push_back(&entry.first);
        first(start,size);
    }

    void record(const char* prefix, const std::string& extra = {}) const {
        std::string line(prefix);
        for (int e : f) {
            line += char('0' + pairs[e][0]);
            line += char('0' + pairs[e][1]);
        }
        line += ' ';
        if (!extra.empty()) line += extra + ' ';
        for (const auto& block : current)
            for (const Row& row : block)
                for (int j = 0; j < size; ++j) line += char('4' + row[j]);
        std::cout << line << '\n';
    }

private:
    // Enumerate directly, closing each of the seven line sums at its last edge.
    std::vector<Row> enumerate(int e) const {
        std::vector<Row> rows;
        Row r{};
        std::array<int,7> sum{}, last{};
        for (int j = 0; j < size; ++j) for (int i : pairs[f[j]]) last[i] = j;
        auto walk = [&](auto&& self, int j) -> void {
            if (j == size) {
                if (allow_row(e,r)) rows.push_back(r);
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

protected:
    // The line-budget check also uses these blocks for prescribed first moments.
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
            if (!allow_block(e,block)) return;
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

private:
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
};
}  // namespace grids
