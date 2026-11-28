// Enumerate two-color projections. Input is written by b_projection_groups.py.
// Output contains the sorted quad IDs of every asymmetric projection in which
// each of the twelve missing-color vertices can individually meet its quotas.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Word = std::uint64_t;
using Bits = std::array<Word, 40>;
using Indices = std::vector<int>;
using Clock = std::chrono::steady_clock;

struct Orbit {
    Indices rows;
    std::vector<std::pair<int, int>> uses;
    Bits compatible{};
};

struct Demand {
    int vertex;
    Word once, twice;
};

struct Column {
    std::array<Word, 60> points{};
    std::array<Word, 36> through{}, permits{};

    bool place(Word once, Word twice, Word open) const {
        if (once == 0) return true;
        Word branch = 0;
        int minimum = 61;
        for (Word vertices = once; vertices; vertices &= vertices - 1) {
            int i = std::countr_zero(vertices);
            Word options = open & through[i];
            int count = std::popcount(options);
            if (count < 1 + int((twice >> i) & 1)) return false;
            if (count < minimum) {
                minimum = count;
                branch = options;
            }
        }
        for (; branch; branch &= branch - 1) {
            int k = std::countr_zero(branch);
            open &= ~(Word{1} << k);
            Word exhausted = points[k] & ~twice;
            Word next = open;
            for (Word v = exhausted; v; v &= v - 1) next &= ~through[std::countr_zero(v)];
            if (place(once & ~exhausted, twice & ~points[k], next)) return true;
        }
        return false;
    }

    bool fits(const Demand& d) const {
        Word open = permits[d.vertex];
        for (int k = 0; k < 60; ++k)
            if (points[k] & ~d.once) open &= ~(Word{1} << k);
        return place(d.once, d.twice, open);
    }
};

class Search {
    int words, seconds;
    std::vector<Word> quads, allowedVertices;
    std::array<Demand, 12> demands;
    std::vector<std::array<int, 2>> transformed;
    std::vector<Orbit> orbits;
    std::vector<Bits> through, doubleUse;
    Indices quota, used, chosen;
    std::ostream& output;
    Clock::time_point start;
    std::uint64_t nodes = 0, symmetric = 0, asymmetric = 0, individual = 0;
    bool timedOut = false;

    void subtract(Bits& pool, const Bits& remove) const {
        for (int w = 0; w < words; ++w) pool[w] &= ~remove[w];
    }

    void indexMoves() {
        std::unordered_map<Word, int> index;
        for (int k = 0; k < int(quads.size()); ++k) index.emplace(quads[k], k);
        transformed.resize(quads.size());
        for (int k = 0; k < int(quads.size()); ++k) {
            for (int swap = 0; swap < 2; ++swap) {
                Word image = 0;
                for (Word points = quads[k]; points; points &= points - 1) {
                    int i = std::countr_zero(points);
                    int j = 18 * ((i / 18 + swap) % 2) + (i + 3) % 18;
                    image |= Word{1} << j;
                }
                transformed[k][swap] = index.at(image);
            }
        }
    }

    void finish() {
        Indices ids;
        Bits present{};
        for (int k : chosen) for (int id : orbits[k].rows) {
            ids.push_back(id);
            present[id / 64] |= Word{1} << (id % 64);
        }
        if (ids.size() != 60) throw std::runtime_error("projection length differs from 60");
        for (int g = 0; g < 2; ++g) {
            bool changes = std::any_of(ids.begin(), ids.end(), [&](int k) {
                int j = transformed[k][g];
                return !(present[j / 64] & (Word{1} << (j % 64)));
            });
            if (!changes) {
                ++symmetric;
                return;
            }
        }
        ++asymmetric;
        Column column;
        for (int i = 0; i < 60; ++i) {
            int k = ids[i];
            Word bit = Word{1} << i;
            column.points[i] = quads[k];
            for (Word v = quads[k]; v; v &= v - 1) column.through[std::countr_zero(v)] |= bit;
            for (Word v = allowedVertices[k]; v; v &= v - 1) column.permits[std::countr_zero(v)] |= bit;
        }
        for (const auto& d : demands) if (!column.fits(d)) return;
        ++individual;
        std::sort(ids.begin(), ids.end());
        for (int k : ids) output << k << ' ';
        output << std::endl;
    }

    void visit(const Bits& available) {
        ++nodes;
        if ((nodes & 32767) == 0 && seconds > 0 && Clock::now() - start >= std::chrono::seconds(seconds)) {
            timedOut = true;
            return;
        }
        int minimum = int(orbits.size()) + 1;
        Bits branch{};
        for (int j = 0; j < int(quota.size()); ++j) {
            int need = quota[j] - used[j];
            if (!need) continue;
            int count = 0;
            for (int w = 0; w < words; ++w) count += std::popcount(available[w] & through[j][w]);
            if (!count) return;
            if (need == 2 && count == 1) {
                bool singleOrbitSuppliesTwo = false;
                for (int w = 0; w < words; ++w)
                    if (available[w] & doubleUse[j][w]) singleOrbitSuppliesTwo = true;
                if (!singleOrbitSuppliesTwo) return;
            }
            if (count < minimum) {
                minimum = count;
                for (int w = 0; w < words; ++w) branch[w] = available[w] & through[j][w];
            }
        }
        if (minimum > int(orbits.size())) {
            finish();
            return;
        }
        // Branch on the first chosen orbit covering this quota. Excluding earlier
        // alternatives avoids duplicate selections even when the quota equals two.
        Bits tail = available;
        for (int w = 0; w < words; ++w) for (Word b = branch[w]; b; b &= b - 1) {
            int offset = std::countr_zero(b);
            int k = 64 * w + offset;
            tail[w] &= ~(Word{1} << offset);
            Bits next = tail;
            for (int i = 0; i < words; ++i) next[i] &= orbits[k].compatible[i];
            for (auto [j, n] : orbits[k].uses) {
                used[j] += n;
                if (used[j] == 2 && n == 1) subtract(next, through[j]);
            }
            chosen.push_back(k);
            visit(next);
            chosen.pop_back();
            for (auto [j, n] : orbits[k].uses) used[j] -= n;
            if (timedOut) return;
        }
    }

public:
    Search(std::istream& input, std::ostream& sink, unsigned seed, int limit)
        : seconds(limit), output(sink) {
        int keys, rows, blocks;
        if (!(input >> keys >> rows >> blocks) || keys < 1 || rows < 1 || blocks < 0 ||
            rows > 2560 || blocks > 2560 || limit < 0) throw std::runtime_error("invalid header");
        words = (blocks + 63) / 64;
        quota.resize(keys);
        used.resize(keys);
        for (int& n : quota) input >> n;
        quads.resize(rows);
        allowedVertices.resize(rows);
        for (int i = 0; i < rows; ++i) input >> quads[i] >> allowedVertices[i];
        orbits.resize(blocks);
        for (auto& o : orbits) {
            int n = 0;
            input >> n;
            o.rows.resize(n);
            for (int& k : o.rows) input >> k;
            input >> n;
            for (int i = 0; i < n; ++i) {
                int j, v;
                input >> j >> v;
                o.uses.emplace_back(j, v);
            }
        }
        for (auto& d : demands) input >> d.vertex >> d.once >> d.twice;
        if (!input) throw std::runtime_error("truncated projection data");
        std::mt19937 engine(seed);
        std::shuffle(orbits.begin(), orbits.end(), engine);
        through.resize(keys);
        doubleUse.resize(keys);
        for (int k = 0; k < blocks; ++k) for (auto [j, n] : orbits[k].uses) {
            Word bit = Word{1} << (k % 64);
            through.at(j)[k / 64] |= bit;
            if (n == 2) doubleUse[j][k / 64] |= bit;
        }
        for (int k = 0; k < blocks; ++k) {
            Bits& legal = orbits[k].compatible;
            legal.fill(~Word{0});
            legal[k / 64] &= ~(Word{1} << (k % 64));
            for (auto [j, n] : orbits[k].uses)
                subtract(legal, n == quota[j] ? through[j] : doubleUse[j]);
        }
        indexMoves();
    }

    void run() {
        Bits available{};
        for (int k = 0; k < int(orbits.size()); ++k) available[k / 64] |= Word{1} << (k % 64);
        start = Clock::now();
        visit(available);
        std::cout << (timedOut ? "TIME_LIMIT" : "EXHAUSTED") << " nodes " << nodes
                  << " symmetric " << symmetric << " asymmetric " << asymmetric
                  << " all_individual " << individual << " seconds "
                  << std::chrono::duration<double>(Clock::now() - start).count() << '\n';
    }
};

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "usage: enumerate input.txt seed seconds output.txt (0 seconds = exhaust)\n";
        return 1;
    }
    try {
        std::ifstream input(argv[1]);
        if (!input) throw std::runtime_error("cannot open input");
        std::ofstream output(argv[4]);
        if (!output) throw std::runtime_error("cannot open output");
        Search search(input, output, std::stoul(argv[2]), std::stoi(argv[3]));
        search.run();
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
