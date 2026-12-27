// Independent star traversal with exact integer pivots, for comparison with search.cpp.
// Shares the input reader. The branch arithmetic and the joins are separate.
#include "prism.hpp"
#include <array>
#include <numeric>
#include <utility>
using namespace prism;

namespace {
// Bareiss divisions here have integral quotients fitting in int64_t.
// Remove powers of two and invert the remaining odd factor modulo 2^64.
struct Divisor {
    M inv;
    int shift;
    void set(I n) {
        require(n > 0);
        shift = countr_zero(M(n));
        M a = M(n) >> shift;
        inv = a;
        for (int i = 0; i < 5; ++i)
            inv *= 2 - a * inv;
        require(inv * a == 1);
    }
    I divide(W x) const {
        I q = bit_cast<I>(M(x >> shift) * inv);
        require(W(q) * original == x);
        return q;
    }
    I original;
};

constexpr I UNIT = DEN / F;
constexpr int BITS = 160;
struct Record {
    M points;
    int id;
    I inner, diag;
};
struct Mask {
    M blocks[BITS];
    void insert(int i) { blocks[i / 64] |= M(1) << (i % 64); }
    bool has(int i) const { return blocks[i / 64] & (M(1) << (i % 64)); }
};
Record a[BITS * 64];
Mask compatible[BITS * 64], partner[BITS * 64], at[36];
int center, special, end0, words, starts[7], ends[7], order[36];
I diag;
I tried[9], passed[9], joined, produced, singular;
int path[9];
ofstream records;

I raw(int i, int j) {
    int sum = C;
    for (int p : R[i].r)
        sum -= R[j].dot[p];
    return sum;
}
// Geometric test for an edge: each prism point incident with one endpoint
// can have at most one other contact with the second endpoint.
bool edge_test(int i, int j) {
    for (int p : R[i].r) {
        int c = (R[j].mask >> p) & 1;
        for (int q : R[j].r)
            c += P[p][q];
        if (c > 1)
            return false;
    }
    return true;
}
I projected(int x, int y, bool adjacent) {
    return 243 * (diag * (raw(a[x].id, a[y].id) - (adjacent ? F : 0)) - a[x].inner * a[y].inner);
}

// All entries are DEN times mixed minors of G/F. A zero pivot marks a
// dependent row. The remaining column must vanish at that elimination step.
I piv[8], triangular[8][8];
Divisor divisor[8];

inline void save(int d, I val) {
    piv[d] = val;
    if (d <= 5) {
        if (val) {
            divisor[d].set(val);
            divisor[d].original = val;
        } else {
            divisor[d] = divisor[d - 1];
        }
    }
}

template <int depth, bool adjacent = false> inline bool append(int candidate) {
    path[depth] = candidate;
    I v = a[candidate].diag;
    I *row = triangular[depth];
    for (int j = 1; j < depth; ++j)
        row[j] = projected(candidate, path[j], adjacent && j == depth - 1);
    for (int j = 1; j < depth; ++j) {
        I p = piv[j], g = row[j];
        if (!p) {
            if (g)
                return false;
            continue;
        }
        W x = W(p) * v - W(g) * g;
        if (x < 0)
            return false;
        v = divisor[j - 1].divide(x);
        for (int k = j + 1; k < depth; ++k)
            row[k] = divisor[j - 1].divide(W(p) * row[k] - W(g) * triangular[k][j]);
    }
    save(depth, v);
    return true;
}

bool allowed(I x) {
    if (x < 0)
        return false;
    while (x && x % 7 == 0)
        x /= 7;
    if ((x % 4) > 1 || (x % 3) == 2)
        return false;
    // Integer binary search, independent of the square-root implementation.
    I left = 0, right = 1LL << 32;
    while (right - left > 1) {
        I m = (right + left) / 2;
        if (W(m) * m <= x)
            left = m;
        else
            right = m;
    }
    return W(left) * left == x;
}

void save_star(int last) {
    I det = piv[7];
    for (int j = 1; j < 7; ++j)
        if (!piv[j])
            det = 0;
    if (!allowed(det))
        return;
    ++produced;
    singular += !det;
    records << center;
    for (int i = 1; i < 8; ++i)
        records << ' ' << a[path[i]].id;
    records << ' ' << a[last].id << ' ' << det << '\n';
}

// Group all ordered-by-index pairs by their union, using independent
// multiplicative mixing and open addressing. Each key stores a list.
struct Duo {
    int x, y, next;
};
vector<Duo> duos;
struct HashEntry {
    M mask;
    int first;
};
vector<HashEntry> table;
unsigned hash_mask;
inline HashEntry &entry(M bits) {
    M m = bits ^ (bits >> 17);
    m *= 0x2545f4914f6cdd1dULL;
    unsigned i = (m >> 32) & hash_mask;
    while (table[i].mask && table[i].mask != bits)
        i = (i + 1) & hash_mask;
    return table[i];
}
void last_pair(M needed, const Mask &live) {
    for (int h = entry(needed).first; h >= 0; h = duos[h].next) {
        auto [x, y, nxt] = duos[h];
        if (!live.has(x) || !live.has(y))
            continue;
        if (special == 4 && (!compatible[x].has(path[5]) || !compatible[x].has(path[6]) ||
                             !compatible[y].has(path[5]) || !compatible[y].has(path[6])))
            continue;
        ++joined;
        if (append<7>(x)) {
            ++passed[7];
            save_star(y);
        }
    }
}
inline int extract(M &x, int block) {
    int v = 64 * block + countr_zero(x);
    x &= x - 1;
    return v;
}

void two_pairs(M single, M twice, const Mask &live) {
    // One endpoint of a remaining edge covers a prescribed point. If every
    // multiplicity is two, either edge does, which only causes duplication.
    const M m = single ? single : twice;
    int p = 0;
    while (!(m & (M(1) << order[p]))) {
        ++p;
        require(p < 36);
    }
    int cut = order[p];
    int nb = (end0 + 63) / 64;
    for (int h = 0; h < nb; ++h) {
        M bits = live.blocks[h] & at[cut].blocks[h];
        while (bits) {
            int x = extract(bits, h);
            M l = a[x].points;
            if (l & ~(single | twice))
                continue;
            ++tried[5];
            if (!append<5>(x))
                continue;
            ++passed[5];
            M need = twice & ~l;
            int req = need ? countr_zero(need) : -1;
            for (int b = 0; b < nb; ++b) {
                M bits2 = live.blocks[b] & partner[x].blocks[b];
                if (req != -1)
                    bits2 &= at[req].blocks[b];
                while (bits2) {
                    int y = extract(bits2, b);
                    M covered = a[y].points | l;
                    if ((twice & ~covered) || (covered & ~(single | twice)))
                        continue;
                    M key = (single ^ covered) | twice;
                    if (entry(key).first < 0)
                        continue;
                    ++tried[6];
                    if (!append<6, true>(y))
                        continue;
                    ++passed[6];
                    last_pair(key, live);
                }
            }
        }
    }
}

// The quota is held as two disjoint masks (single and twice). A branch
// removes one of the still-uncovered neighbours from the centre's row.
template <int level, int contacts> void choose(unsigned todo, M single, M twice, const Mask &live) {
    int next = -1, minimum = 1000000;
    for (int i = contacts - 1; i >= 0; --i)
        if (todo & (1u << i)) {
            int cnt = 0;
            for (int j = starts[i]; j < ends[i]; ++j)
                cnt += popcount(live.blocks[j]);
            if (cnt < minimum) {
                minimum = cnt;
                next = i;
            }
        }
    if (!minimum)
        return;
    require(next != -1);
    for (int block = starts[next]; block < ends[next]; ++block) {
        M options = live.blocks[block];
        while (options) {
            int i = extract(options, block);
            M points = a[i].points;
            if (points & ~(single | twice))
                continue;
            M left = single ^ points, double_left = twice & ~points;
            if constexpr (level == 6)
                if (double_left || entry(left).first < 0)
                    continue;
            ++tried[level];
            if (!append<level>(i))
                continue;
            ++passed[level];
            Mask child;
            int nwords = level == contacts ? (end0 + 63) / 64 : words;
            for (int j = 0; j < nwords; ++j)
                child.blocks[j] = live.blocks[j] & compatible[i].blocks[j];
            if constexpr (level < contacts)
                choose<level + 1, contacts>(todo & ~(1u << next), left, double_left, child);
            else if constexpr (contacts == 4)
                two_pairs(left, double_left, child);
            else
                last_pair(left, child);
        }
    }
}

void enumerate(int id) {
    center = reps[id];
    diag = R[center].q;
    save(0, diag * UNIT);
    M once = 0, twice = 0;
    vector<int> fixed;
    for (int j = 0; j < 36; ++j) {
        int cnt = (R[center].mask >> j) & 1;
        for (int i : R[center].r)
            cnt += P[j][i];
        require(cnt <= 2);
        if (cnt == 0)
            twice |= M(1) << j;
        if (cnt == 1) {
            once |= M(1) << j;
            if ((R[center].mask >> j) & 1)
                fixed.push_back(j);
        }
    }
    special = fixed.size();
    require(special == 4 || special == 6);
    vector<Record> groups[37];
    for (int i = n - 1; i >= 0; --i) {
        M set = R[i].mask;
        M ov = set & R[center].mask;
        if (popcount(ov) > 1 || (set & ~(once | twice)) || !edge_test(center, i))
            continue;
        if (R[i].q < diag) {
            int count = 0;
            for (int u : R[i].r)
                for (int v : R[i].r)
                    count += P[u][v];
            if (count < 4)
                continue;
        }
        I g = raw(center, i) - F;
        I d = 243 * (diag * R[i].q - g * g);
        if (d >= 0)
            groups[ov ? countr_zero(ov) : 36].push_back(Record{set, i, g, d});
    }
    Mask mask{};
    int size = 0;
    auto place = [&](int h) {
        for (const auto &v : groups[h]) {
            require(size < 64 * BITS);
            a[size] = v;
            mask.insert(size);
            for (int j : R[v.id].r)
                at[j].insert(size);
            ++size;
        }
    };
    place(36);
    end0 = size;
    size = 64 * ((size + 63) / 64);
    for (int j = 0; j < special; ++j) {
        starts[j] = size / 64;
        place(fixed[j]);
        size = 64 * ((size + 63) / 64);
        ends[j] = size / 64;
    }
    words = size / 64;
    for (int x = 0; x < size; ++x)
        if (mask.has(x))
            for (int y = x + 1; y < size; ++y)
                if (mask.has(y)) {
                    int s = popcount(a[x].points & a[y].points);
                    if (s > 1)
                        continue;
                    auto ok = [&](bool edge) {
                        I g = projected(x, y, edge);
                        return W(g) * g <= W(a[x].diag) * a[y].diag;
                    };
                    if (ok(false)) {
                        compatible[x].insert(y);
                        compatible[y].insert(x);
                    }
                    if (y < end0 && !s && ok(true) && edge_test(a[x].id, a[y].id) &&
                        edge_test(a[y].id, a[x].id)) {
                        partner[x].insert(y);
                        partner[y].insert(x);
                        duos.push_back(Duo{x, y, -1});
                    }
                }
    int freq[36] = {};
    for (int j = 0; j < end0; ++j)
        for (int t : R[a[j].id].r)
            ++freq[t];
    iota(order, order + 36, 0);
    sort(order, order + 36, [&](int i, int j) { return pair(freq[i], -i) < pair(freq[j], -j); });
    hash_mask = bit_ceil(unsigned(duos.size() * 2 + 2)) - 1;
    table.assign(hash_mask + 1, HashEntry{0, -1});
    for (int i = 0; i < int(duos.size()); ++i) {
        auto &d = duos[i];
        M key = a[d.x].points | a[d.y].points;
        auto &e = entry(key);
        d.next = e.first;
        e.mask = key;
        e.first = i;
    }
    if (special == 4)
        choose<1, 4>(15, once, twice, mask);
    else
        choose<1, 6>(63, once, twice, mask);
    records.close();
    require(bool(records));
    cout << center << ' ' << duos.size();
    for (int i = 1; i <= 6; ++i)
        cout << ' ' << tried[i] << ' ' << passed[i];
    cout << ' ' << joined << ' ' << passed[7] << ' ' << produced << ' ' << singular << '\n';
}
} // namespace
int main(int argc, char **argv) {
    require(argc == 4);
    init(argv[1]);
    int id = stoi(argv[2]);
    require(id >= 0 && id < k);
    records.open(argv[3]);
    require(bool(records));
    enumerate(id);
}
