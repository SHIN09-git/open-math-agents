// Alternative enumeration of the 2-factors and all multiset covers.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Quad = array<int, 4>;
using Rows = array<int, 12>;
using Six = array<Quad, 6>;
int endmask[12];
Rows neighbors{};
vector<Rows> sym;
set<Rows> graphs;
long long ok = 0, parts = 0;
constexpr int all = 4095;
void init() {
    int pos[64]{};
    for (int x = 0; x < 12; x++) {
        int f = x / 4, g = (f + 1) % 3;
        endmask[x] = (1 << (2 * f + x % 4 / 2)) | (1 << (2 * g + x % 2));
        pos[endmask[x]] = x;
    }
    array<int, 6> p{0, 1, 2, 3, 4, 5};
    do {
        if (p[0] / 2 != p[1] / 2 || p[2] / 2 != p[3] / 2 || p[4] / 2 != p[5] / 2)
            continue;
        Rows r{};
        for (int i = 0; i < 12; i++) {
            int t = 0;
            for (int j = 0; j < 6; j++)
                if (endmask[i] >> j & 1)
                    t |= 1 << p[j];
            r[i] = pos[t];
        }
        sym.push_back(r);
    } while (next_permutation(p.begin(), p.end()));
}
inline int pc(int x) {
    return popcount(unsigned(x));
}
// Along x-y-z, the other two vertices may not both see an endpoint
// on either line indexing y. With its mate or the edge to y this
// would exceed the common-neighbour allowance.
bool fine(int x, int y, int z) {
    int closed = endmask[y] | ((endmask[y] & 21) << 1) | ((endmask[y] & 42) >> 1);
    return !(closed & endmask[x] & endmask[z]);
}
void accept() {
    for (int i = 0; i < 12; i++) {
        for (int j = 0; j < i; j++) {
            if (pc(endmask[i] & endmask[j]) + pc(neighbors[i] & neighbors[j]) +
                    int(neighbors[i] >> j & 1) >
                2)
                return;
        }
    }
    ++ok;
    Rows best = neighbors;
    for (auto &p : sym) {
        Rows alt{};
        for (int i = 0; i < 12; i++)
            for (int j = neighbors[i]; j; j &= j - 1)
                alt[p[i]] |= 1 << p[countr_zero(unsigned(j))];
        best = min(best, alt);
    }
    graphs.insert(best);
}
void link(int x, int y) {
    neighbors[x] ^= 1 << y;
    neighbors[y] ^= 1 << x;
}
void cycles(int left);
// Start each cycle at the least unused vertex. Taking the smaller
// of its two neighbours first removes reversal, even for triangles.
void path(int first, int next, int prev, int last, int rem) {
    if (prev != first && next < last && fine(prev, last, first) && fine(last, first, next)) {
        link(first, last);
        cycles(rem);
        link(first, last);
    }
    for (int j = rem; j; j &= j - 1) {
        int x = countr_zero(unsigned(j));
        if (!fine(prev, last, x))
            continue;
        link(last, x);
        path(first, next, last, x, rem ^ (1 << x));
        link(last, x);
    }
}
void cycles(int left) {
    if (!left) {
        accept();
        return;
    }
    if (pc(left) < 3)
        return;
    int i = countr_zero(unsigned(left));
    left ^= 1 << i;
    for (int j = left; j; j &= j - 1) {
        int x = countr_zero(unsigned(j));
        link(i, x);
        path(i, x, i, x, left ^ (1 << x));
        link(i, x);
    }
}
vector<Quad> partitions;
Quad temp{};
// Precompute all 15400 partitions before imposing graph constraints.
void divide(int set, int idx) {
    if (!set) {
        partitions.push_back(temp);
        return;
    }
    int x = int(bit_width(unsigned(set))) - 1;
    set ^= 1 << x;
    for (int i = set; i; i &= i - 1)
        for (int j = i & (i - 1); j; j &= j - 1) {
            int p = (i & -i) | (j & -j);
            temp.at(idx) = (1 << x) | p;
            divide(set ^ p, idx + 1);
        }
}
struct Match {
    const Rows &nb;
    int q[12][12]{}, id[12][12]{};
    int need[66]{}, n = 0;
    vector<int> use[66];
    vector<Quad> blocks;
    vector<array<int, 12>> take;
    Six trace{};
    set<Six> output;
    explicit Match(const Rows &r) : nb(r) {}
    bool allowed(int t) {
        int per[6]{};
        for (int x = 0; x < 12; x++) {
            if (pc(t & nb[x]) + ((t >> x) & 1) > 2)
                return false;
            if (t >> x & 1) {
                for (int i = 0; i < 6; i++)
                    if ((endmask[x] >> i & 1) && ++per[i] > 2)
                        return false;
                for (int y = 0; y < x; y++)
                    if ((t >> y & 1) && q[x][y] == 0)
                        return false;
            }
        }
        return true;
    }
    void prepare() {
        for (int x = 0; x < 12; x++)
            for (int y = 0; y < x; y++) {
                int z = 2 - pc(endmask[x] & endmask[y]) - pc(nb[x] & nb[y]) - int(nb[x] >> y & 1);
                q[x][y] = q[y][x] = z;
                id[x][y] = id[y][x] = n;
                need[n++] = z;
            }
        bool good[4096]{};
        int conflict[4096]{};
        for (int i = 0; i < 12; i++)
            for (int j = 0; j < i; j++)
                for (int k = 0; k < j; k++) {
                    int t = (1 << i) | (1 << j) | (1 << k);
                    good[t] = allowed(t);
                    if (!good[t])
                        continue;
                    for (int x = 0; x < 12; x++)
                        if (!(nb[x] & ~t))
                            conflict[t] |= 1 << x;
                }
        for (auto v : partitions) {
            if (!good[v[0]] || !good[v[1]] || !good[v[2]] || !good[v[3]])
                continue;
            bool works = false;
            for (int j : {1, 2, 3}) {
                int k = (j == 1 ? 2 : 1), l = 6 - j - k;
                auto reject = [&](int a, int b) {
                    return (conflict[v[a]] & v[b]) || (conflict[v[b]] & v[a]);
                };
                if (!reject(0, k) && !reject(0, l) && !reject(j, k) && !reject(j, l))
                    works = true;
            }
            if (!works)
                continue;
            array<int, 12> r{};
            int z = 0;
            for (int t : v) {
                for (int u = t; u; u &= u - 1)
                    for (int b = u & (u - 1); b; b &= b - 1) {
                        int a = id[countr_zero(unsigned(u))][countr_zero(unsigned(b))];
                        use[a].push_back(int(blocks.size()));
                        r[z++] = a;
                    }
            }
            if (z != 12)
                throw runtime_error("size");
            sort(v.begin(), v.end(), [](int a, int b) { return (a & -a) < (b & -b); });
            blocks.push_back(v);
            take.push_back(r);
        }
        parts += blocks.size();
    }
    // This version uses an explicit residual count for every unordered
    // pair and tries every class containing a selected unfilled pair.
    void back(int level) {
        if (level == 6) {
            Six s = trace;
            sort(s.begin(), s.end());
            output.insert(s);
            return;
        }
        int sel = -1;
        for (int i = 0; i < n; i++)
            if (need[i] && (sel < 0 || use[i].size() < use[sel].size()))
                sel = i;
        if (sel < 0)
            throw runtime_error("need");
        for (int k : use[sel]) {
            const auto &r = take[k];
            bool fit = true;
            for (int t : r)
                if (!need[t]) {
                    fit = false;
                    break;
                }
            if (!fit)
                continue;
            for (int t : r)
                --need[t];
            trace.at(level) = blocks[k];
            back(level + 1);
            for (int t : r)
                ++need[t];
        }
    }
    void solve() {
        prepare();
        back(0);
        for (auto &s : output) {
            for (int i : nb)
                cout << i << ' ';
            for (auto v : s)
                for (int t : v)
                    cout << t << ' ';
            cout << '\n';
        }
    }
};
int main() {
    init();
    cycles(all);
    divide(all, 0);
    if (sym.size() != 48 || partitions.size() != 15400)
        throw runtime_error("precomputation");
    size_t covered = 0, rows = 0;
    for (const auto &v : graphs) {
        Match m(v);
        m.solve();
        rows += m.output.size();
        covered += !m.output.empty();
    }
    cout << "END " << ok << " " << graphs.size() << " " << parts << " " << covered << " " << rows
         << endl;
    if (!cout)
        throw runtime_error("output error");
}
