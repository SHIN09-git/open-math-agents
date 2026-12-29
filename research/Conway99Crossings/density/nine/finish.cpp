// Independent replay of B tables. No include files from the enumerator.
// Row-wise generation of matrices and signed integer equations.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <limits>
#include <string_view>
#include <map>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace verify {
using i64 = std::int64_t;
using u64 = std::uint64_t;
using Id = std::uint16_t;
using Byte = std::uint8_t;
using Four = std::array<int, 4>;
using Vectors = std::bitset<81>;
// A linear projection of all eleven columns. Each compare involves
// at most (12+4)*4 units per column. Bound the entire signed sum.
constexpr int base = 48;
constexpr i64 bound() {
    i64 sum = 0;
    for (int t = 0; t < 11; t++) sum = sum * base + 64;
    return sum;
}
static_assert(bound() < std::numeric_limits<i64>::max());

void require(bool ok) {
    if (!ok) throw std::logic_error("invalid data or capacity exceeded");
}
struct Matrix {
    Id transpose = 0;
    Byte rows[4]{};
    Id sum[16]{}; // B times the indicator of each subset, four octal digits.
};
struct Catalog {
    std::unique_ptr<Matrix[]> data{new Matrix[65536]{}};
    int intersection[21][21]{};
    std::array<std::string, 21> labels;
    struct List {
        std::vector<Id> options;
    };
    std::map<int, List> cache;
    std::array<Byte, 4096> ternary;
    Vectors safe[81], goal[3];
    Catalog() {
        int k = 0;
        for (int i = 0; i < 7; i++)
            for (int j = i + 1; j < 7; j++) labels[k++] = std::to_string(i) + std::to_string(j);
        for (int i = 0; i < 21; i++)
            for (int j = 0; j < 21; j++)
                for (char a : labels[i])
                    for (char b : labels[j]) intersection[i][j] += a == b;
        for (int z = 0; z < 65536; z++) {
            auto& b = data[z];
            for (int j = 0; j < 4; j++) {
                b.rows[j] = (z >> (4 * j)) & 15;
                for (int y = 0; y < 4; y++)
                    if (b.rows[j] >> y & 1) b.transpose |= Id(1u << (4 * y + j));
            }
            for (int m = 0; m < 16; m++)
                for (int j = 0; j < 4; j++)
                    b.sum[m] |= Id(std::popcount(unsigned(b.rows[j] & m)) << (3 * j));
        }
        ternary.fill(255);
        for (int i = 0; i < 81; i++) {
            int t = i, z = 0, ones = 0, total = 0;
            for (int j = 0; j < 4; j++) {
                int d = t % 3;
                z += d << (3 * j);
                ones += d == 1;
                total += d;
                t /= 3;
            }
            ternary[z] = Byte(i);
            if (total == 8) goal[0].set(i);
            if (total == 6 && ones == 2) goal[1].set(i);
            if (total == 4 && ones == 2) goal[2].set(i);
            for (int j = 0; j < 81; j++) {
                bool ok = true;
                for (int b = 1; b <= 27; b *= 3) ok &= i / b % 3 + j / b % 3 < 3;
                if (ok) safe[i].set(j);
            }
        }
    }
    // Construct matrices only for margins actually needed, one row at a time.
    const std::vector<Id>& matrices(Four a, Four b, bool self) {
        int code = int(self);
        for (int d : a) code = code * 5 + d;
        for (int d : b) code = code * 5 + d;
        auto [it, first] = cache.try_emplace(code);
        auto& opts = it->second.options;
        if (first) {
            auto fill = [&](auto&& visit, int j, unsigned z) -> void {
                if (j == 4) {
                    if (b != Four{}) return;
                    if (!self || (!(z & 0x8421u) && data[z].transpose == z)) opts.push_back(Id(z));
                    return;
                }
                for (unsigned m = 0; m < 16; m++)
                    if (std::popcount(m) == a[j]) {
                        bool ok = true;
                        for (int k = 0; k < 4; k++)
                            if (m >> k & 1u) ok &= --b[k] >= 0;
                        if (ok) visit(visit, j + 1, z | (m << (4 * j)));
                        for (int k = 0; k < 4; k++)
                            if (m >> k & 1u) ++b[k];
                    }
            };
            fill(fill, 0, 0);
            require(opts.size() <= 96);
        }
        return opts;
    }
};
struct Domain {
    int n = 0;
    Id matrix[96]{};
    Id rowset[8]{};
};
struct Group {
    int variable, side;
};
struct Item {
    i64 value;
    u64 bits;
};
struct Wave {
    unsigned mask[6];
    i64 val[6];
    int first, n;
    Group view;
};
struct Cell {
    Group row, b;
    int used;
    Byte options[81];
    struct Witness {
        Byte coeff, mask, id;
    };
    int num;
    Witness record[576];
};

class Audit {
    Catalog& cat;
    int col[21]{};
    i64 sums[21][16]{};
    int margins[21][4][21]{};
    Group orientation[21][21];
    int ends[231][2]{};
    std::vector<Domain> dom;
    std::vector<int> due;
    bool active[84]{};
    std::unique_ptr<Item[]> left{new Item[16384]}, right{new Item[16384]};
    std::unique_ptr<Cell[]> cells{new Cell[21]};
    std::array<int, 1764> preference;
    int used = 0;

    void mark(int x) {
        if (!active[x]) {
            active[x] = true;
            due.push_back(x);
        }
    }
    const Matrix& matrix(Group c, int i) const {
        Id z = dom[c.variable].matrix[i];
        if (c.side) z = cat.data[z].transpose;
        return cat.data[z];
    }
    unsigned masks(Group c, int x) const { return dom[c.variable].rowset[c.side * 4 + x]; }
    void update(int f) {
        auto& d = dom[f];
        Id now[8]{};
        for (int j = 0; j < d.n; j++) {
            auto& a = cat.data[d.matrix[j]];
            auto& b = cat.data[a.transpose];
            for (int i = 0; i < 4; i++) {
                now[i] |= Id(1u << a.rows[i]);
                now[i + 4] |= Id(1u << b.rows[i]);
            }
        }
        for (int k = 0; k < 8; k++)
            if (now[k] != d.rowset[k]) {
                d.rowset[k] = now[k];
                mark(4 * ends[f][k / 4] + k % 4);
            }
        ++used;
    }
    template <class Check> bool filter(int f, Check allowed) {
        auto& d = dom[f];
        int n = 0;
        for (int j = 0; j < d.n; j++)
            if (allowed(j)) d.matrix[n++] = d.matrix[j];
        if (!n) return false;
        if (n < d.n) {
            d.n = n;
            update(f);
        }
        return true;
    }
    bool limit(Group a, int x, unsigned allow) {
        unsigned live = masks(a, x);
        if (!(live & ~allow)) return true;
        return filter(a.variable, [&](int k) { return allow >> matrix(a, k).rows[x] & 1u; });
    }

    static void extend(Item* l, int& n, const Wave& w) {
        require(n * w.n <= 16384);
        for (int j = w.n - 1; j >= 0; j--)
            for (int i = 0; i < n; i++)
                l[i + n * j] = {l[i].value + w.val[j], l[i].bits | (u64(1) << (w.first + j))};
        n *= w.n;
    }
    // Sort both lists, then move inward to mark every complementary sum.
    bool equation(int vertex) {
        int e = vertex / 4, x = vertex % 4;
        i64 goal = -4 * sums[e][u64(1) << x];
        Wave waves[12];
        int n = 0, bits = 0;
        for (int h = 0; h < 21; h++)
            if (margins[e][x][h]) {
                auto ref = orientation[e][h];
                require(n < 12);
                auto& w = waves[n];
                w.first = bits;
                w.n = 0;
                w.view = ref;
                for (unsigned m = masks(ref, x); m; m &= m - 1) {
                    int r = std::countr_zero(m);
                    int i = 0;
                    while (i < w.n && w.val[i] != sums[h][r]) ++i;
                    if (i == w.n) {
                        require(i < 6);
                        w.mask[i] = 0;
                        w.val[i] = sums[h][r];
                        w.n++;
                    }
                    w.mask[i] |= 1u << r;
                }
                require(w.n);
                if (w.n == 1)
                    goal -= w.val[0];
                else {
                    bits += w.n;
                    ++n;
                }
            }
        if (!n) return goal == 0;
        require(bits <= 48);
        Item *l = left.get(), *r = right.get();
        int a = 1, b = 1;
        l[0] = r[0] = {0, 0};
        for (int i = n - 1; i >= 0; i--)
            if (a < b)
                extend(l, a, waves[i]);
            else
                extend(r, b, waves[i]);
        auto cmp = [](const Item& x, const Item& y) { return x.value < y.value; };
        std::sort(l, l + a, cmp);
        std::sort(r, r + b, cmp);
        u64 valid = 0;
        for (int i = 0, j = b - 1; i < a && j >= 0;) {
            if (l[i].value + r[j].value < goal)
                ++i;
            else if (l[i].value + r[j].value > goal)
                --j;
            else {
                auto v = l[i].value, u = r[j].value;
                while (i < a && l[i].value == v) valid |= l[i++].bits;
                while (j >= 0 && r[j].value == u) valid |= r[j--].bits;
            }
        }
        if (!valid) return false;
        if (valid == (u64(1) << bits) - 1) return true;
        for (int i = 0; i < n; i++) {
            unsigned allow = 0;
            auto& w = waves[i];
            for (int j = 0; j < w.n; j++)
                if (valid >> (w.first + j) & 1u) allow |= w.mask[j];
            if (!limit(w.view, x, allow)) return false;
        }
        return true;
    }
    bool equations() {
        while (!due.empty()) {
            int x = due.back();
            due.pop_back();
            active[x] = false;
            if (!equation(x)) return false;
        }
        return true;
    }
    bool contacts(int vertex, int h) {
        int e = vertex / 4, x = vertex % 4;
        Vectors prefix[22];
        prefix[0].set(0);
        int n = 0;
        // For a fixed x, the four coordinates count common corners
        // with group h. Add the direct edge by including x in its own
        // neighbourhood for just this product. The diagonal is ignored.
        for (int f = 0; f < 21; f++) {
            auto a = orientation[e][f], b = orientation[h][f];
            unsigned live = masks(a, x);
            if ((live == 1 && f != e) || dom[b.variable].matrix[0] == 0) continue;
            auto& piece = cells[n];
            piece.row = a;
            piece.b = b;
            piece.num = piece.used = 0;
            bool distinct[81]{};
            auto& d = dom[b.variable];
            for (int j = 0; j < d.n; j++) {
                auto& m = matrix(b, j);
                unsigned set = e == h ? 1u << m.rows[x] : live;
                for (unsigned s = set; s; s &= s - 1) {
                    int row = std::countr_zero(s);
                    int cols = row | (f == e ? 1 << x : 0);
                    unsigned z = m.sum[cols];
                    if (e == h) z &= ~(7u << (3 * x));
                    auto v = cat.ternary[z];
                    if (v >= 81) continue;
                    if (!distinct[v]) {
                        piece.options[piece.used++] = v;
                        distinct[v] = true;
                    }
                    require(piece.num < 576);
                    piece.record[piece.num++] = {v, Byte(row), Byte(j)};
                }
            }
            if (!piece.used) return false;
            if (piece.used == 1 && piece.options[0] == 0 && piece.num == d.n * std::popcount(live))
                continue;
            for (int i = 0; i < piece.used; i++) {
                auto v = piece.options[i];
                prefix[n + 1] |= (prefix[n] & cat.safe[v]) << v;
            }
            if (prefix[n + 1].none()) return false;
            ++n;
        }
        Vectors goal = cat.goal[cat.intersection[e][h]] & prefix[n];
        if (goal.none()) return false;
        unsigned rows[21]{};
        // All right-hand blocks are different. Postpone restrictions on
        // the left until the indices into the right domains are consumed.
        for (int j = n - 1; j >= 0; j--) {
            auto& piece = cells[j];
            Vectors old;
            bool good[81]{}, keep[96]{};
            for (int i = 0; i < piece.used; i++) {
                int v = piece.options[i];
                auto p = (goal >> v) & cat.safe[v] & prefix[j];
                if (p.any()) {
                    old |= p;
                    good[v] = true;
                }
            }
            for (int i = 0; i < piece.num; i++) {
                auto z = piece.record[i];
                if (good[z.coeff]) {
                    rows[j] |= 1u << z.mask;
                    keep[z.id] = true;
                }
            }
            if (!filter(piece.b.variable, [&](int k) { return keep[k]; })) return false;
            goal = old;
        }
        for (int j = 0; j < n; j++)
            if (!limit(cells[j].row, x, rows[j])) return false;
        return true;
    }

    bool reduce() {
        for (;;) {
            if (!equations()) return false;
            int start = used;
            for (int k = 0; k < int(preference.size()); k++) {
                int p = preference[k];
                if (!contacts(p / 21, p % 21)) {
                    std::swap(preference[k], preference[k / 2]);
                    return false;
                }
            }
            if (used == start) return true;
        }
    }
    void reset() {
        due.clear();
        std::fill_n(active, 84, false);
    }
    // Try one matrix at a time, always starting from the same reduced
    // domains for that block. The fast pass stops at the first survivor.
    // In the second pass only the pivot loses its failed choices; no
    // restrictions local to one surviving branch are carried over.
    bool branch(bool prune) {
        std::vector<std::pair<int, int>> variables;
        for (int i = 0; i < int(dom.size()); i++)
            if (dom[i].n > 1) variables.emplace_back(dom[i].n, i);
        std::sort(variables.begin(), variables.end());
        auto snapshot = dom;
        for (auto [initial, i] : variables) {
            int n = snapshot[i].n;
            require(n <= initial);
            if (n == 1) continue;
            std::bitset<96> keep;
            for (int k = 0; k < n; k++) {
                dom = snapshot;
                reset();
                require(filter(i, [&](int j) { return k == j; }));
                if (reduce()) {
                    keep.set(k);
                    if (!prune) break;
                }
            }
            if (keep.none()) return false;
            if (prune && int(keep.count()) < n) {
                dom = snapshot;
                reset();
                require(filter(i, [&](int j) { return keep.test(j); }));
                if (!reduce()) return false;
                snapshot = dom;
            }
        }
        dom = snapshot;
        reset();
        return true;
    }

  public:
    explicit Audit(Catalog& all) : cat(all), dom(231) {
        for (int i = 0; i < 21; i++)
            for (int j = 0; j < 84; j++) preference[i * 84 + j] = j * 21 + ((j / 4 + i) % 21);
    }
    bool verify(const std::string& key, const std::string& digits, bool separate) {
        require(key.size() == 22 && digits.size() == 924);
        int count = 0;
        for (int e = 0; e < 21; e++) {
            col[e] = -1;
            if (key.substr(2 * count, 2) == cat.labels[e]) col[e] = count++;
        }
        require(count == 11);
        for (int g = 0; g < 21; g++) {
            for (int x = 0; x < 4; x++) {
                int i = (4 * g + x) * 11;
                i64 z = 0;
                for (int t = 0; t < 11; t++) {
                    int v = digits[i + t] - '4';
                    require(-4 <= v && v <= 2);
                    z = base * z + v;
                }
                sums[g][u64(1) << x] = z;
                int total = 0;
                for (int h = 0; h < 21; h++) {
                    int v = col[h] < 0 ? 0 : digits[i + col[h]] - '4';
                    int d = (h == g ? 2 : 1 - cat.intersection[g][h]) - v;
                    require(0 <= d && d <= 4);
                    margins[g][x][h] = d;
                    total += d;
                }
                require(total == 12);
            }
            for (int m = 1; m < 16; m++)
                if (m & (m - 1)) sums[g][m] = sums[g][m & (m - 1)] + sums[g][m & -m];
        }
        reset();
        used = 0;
        count = 0;
        for (int h = 0; h < 21; h++)
            for (int g = 0; g <= h; g++) {
                Four a{}, b{};
                for (int j = 0; j < 4; j++) {
                    a[j] = margins[g][j][h];
                    b[j] = margins[h][j][g];
                }
                const auto& all = cat.matrices(a, b, g == h);
                require(!all.empty());
                int i = count++;
                orientation[h][g] = {i, 1};
                orientation[g][h] = {i, 0};
                ends[i][0] = g;
                ends[i][1] = h;
                dom[i].n = int(all.size());
                std::copy(all.begin(), all.end(), dom[i].matrix);
                update(i);
            }
        for (int i = 0; i < 84; i++) mark(i);
        if (!reduce() || !branch(false)) return true;
        return !separate && !branch(true);
    }
};
} // namespace verify

int main(int argc, char** argv) {
    try {
        bool rare = false, separate = false;
        for (int i = 1; i < argc; i++) {
            std::string_view arg(argv[i]);
            if (arg == "--open" && !rare)
                rare = true;
            else if (arg == "--separate" && !separate)
                separate = true;
            else
                throw std::invalid_argument("usage: finish [--open] [--separate] < log");
        }
        std::ios::sync_with_stdio(false);
        std::cin.tie(nullptr);
        verify::Catalog cat;
        verify::Audit test(cat);
        verify::u64 n = 0, weight = 0, left = 0;
        std::string line;
        while (std::getline(std::cin, line)) {
            std::istringstream in(line);
            std::string label, key, table, extra;
            if (!(in >> label)) continue;
            if (label == "G" || label == "F" || label == "#" || label == "Part" ||
                label == "Labelled")
                continue;
            if (label != "B" && label != "OPEN") throw std::invalid_argument("unknown input record");
            int w;
            if (!(in >> key >> w >> table) || w < 1 || w > 5040 || (in >> extra))
                throw std::invalid_argument("invalid block record");
            if ((label == "OPEN") != rare) continue;
            if (!test.verify(key, table, separate)) {
                std::cout << "LEFT " << key << " " << w << " " << table << '\n';
                ++left;
            }
            ++n;
            weight += w;
        }
        if (!std::cin.eof() || std::cin.bad() || !n)
            throw std::invalid_argument("input failure or no selected records");
        std::cout << (rare ? "OPEN" : "B") << " checked " << n << " weighted " << weight << " left "
                  << left << std::endl;
        return left ? 1 : 0;
    } catch (const std::exception& e) {
        std::cerr << "Check failed: " << e.what() << '\n';
        return 2;
    }
}
