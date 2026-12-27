// Enumerate local stars at a representative chosen by the minimum-q rule.
// Invoke in a new process for each centre. See README.md for the proof of coverage.
#include "prism.hpp"
using namespace prism;

// After projecting off the centre, apply the two-vector Gram inequality.
inline bool psd3(int x, int y, int z, int g, int u, int v) {
    I a = R[x].q, b = R[y].q, c = R[z].q;
    return W(a * b - I(g) * g) * (a * c - I(u) * u) >= W(a * v - I(g) * u) * (a * v - I(g) * u);
}

// A one-sided integer Cholesky filter. No false rejection is permitted.
// The diagonal allowance dominates the errors in all seven off-diagonal entries.
// principal_minor() below uses the *unperturbed* integers.
constexpr I Scale = 1 << 24, Add = 1 << 26, MaxL = 5000000;
struct Tri {
    I L[8][8], iv[8];
    void set(int k, I r) {
        I u = root(r) + 1;
        require(u <= MaxL);
        L[k][k] = u;
        iv[k] = (1LL << 48) / u;
    }
    template <int d> bool put(int *gs, int q) {
        I r = q * Scale + Add;
        auto z = L[d];
        for (int i = 0; i < d; i++) {
            I c = I(gs[i]) * Scale;
            for (int j = 0; j < i; j++)
                c -= z[j] * L[i][j];
            I v = I((W(c) * iv[i]) >> 48);
            if (v > MaxL || v < -MaxL)
                return false;
            z[i] = v;
            r -= v * v;
            if (r < 0)
                return false;
        }
        set(d, r);
        return true;
    }
};
// A singular or negative leading pivot is forwarded for full checking by extend.cpp.
I principal_minor(int (&g)[8][8]) {
    I U[8][8];
    for (int i = 0; i < 8; i++)
        for (int j = 0; j <= i; j++)
            U[i][j] = (DEN / F) * g[i][j];
    I last = DEN;
    for (int k = 0; k < 7; k++) {
        I p = U[k][k];
        if (p <= 0)
            return 0;
        for (int i = k + 1; i < 8; i++)
            for (int j = k + 1; j <= i; j++) {
                U[i][j] = minor_step(p, U[i][j], U[i][k], U[j][k], last);
            }
        last = p;
    }
    return U[7][7];
}
// A bit represents one admissible neighbour of the centre. First come rows
// disjoint from the centre, then one block per isolated point of its six-set.
constexpr int N = 10000, BW = 160;
struct alignas(64) Bits {
    M b[BW];
    void set(int j) { b[j >> 6] |= 1ull << (j & 63); }
    bool get(int j) const { return (b[j >> 6] >> (j & 63)) & 1; }
};
struct Vec {
    M mask;
    int z, g;
    int v[6];
    int dot[36];
    int prod(const Vec &a) const {
        return C -
               (dot[a.v[0]] + dot[a.v[1]] + dot[a.v[2]] + dot[a.v[3]] + dot[a.v[4]] + dot[a.v[5]]);
    }
} T[N];
int ns, sroot, sz, bsz, si[10], ei[10], b0;
Bits compat[N], mate[N], contains[D];
M initial, dups;
int chosen[8], g[8][8];
Tri tri;
I accepted[8], tested[8];
int unpaired;

I good = 0, full = 0, sing = 0;
ofstream out;

template <int d> inline bool add(int x, bool paired = false) {
    auto &a = T[x];
    chosen[d] = x;
    auto arr = g[d];
    arr[d] = R[a.z].q;
    arr[0] = a.g;
    for (int j = 1; j < d; j++)
        arr[j] = T[chosen[j]].prod(a);
    if (paired)
        arr[d - 1] -= F;
    return tri.put<d>(arr, arr[d]);
}
constexpr int H = 1 << 21;
// A pair is an edge between two far neighbours of the centre. Their two
// disjoint six-sets have a 12-point union. The chained hash keeps every pair.
// The smaller bit table is only a negative test before an exact lookup.
struct Pair {
    M m;
    int a, b, l;
};
vector<Pair> pairs_by_union;
int heads[H];
inline int hashm(M m) {
    return (m * 0x9e3779b97f4a7c15ULL) >> (64 - 21);
}
constexpr int BF = 1 << 22;
M bloom[BF / 64];
inline int bh(M m) {
    return (m * 0xa8493123cc2beba3ULL) >> (64 - 22);
}
inline bool might(M m) {
    int i = bh(m);
    return (bloom[i >> 6] >> (i & 63)) & 1;
}
struct MaskBlock {
    alignas(64) M b[BW];
};
MaskBlock blocked[4][512];
int bycount[36], pivots[36];
I countL = 0, foundpair = 0;
void complete(M m, const Bits *b) {
    countL++;
    for (int t = heads[hashm(m)]; t >= 0; t = pairs_by_union[t].l) {
        auto &p = pairs_by_union[t];
        if (p.m != m)
            continue;
        if (!b->get(p.a) || !b->get(p.b))
            continue;
        if (unpaired == 4) {
            if (!compat[chosen[5]].get(p.a) || !compat[chosen[5]].get(p.b) ||
                !compat[chosen[6]].get(p.a) || !compat[chosen[6]].get(p.b))
                continue;
        }
        ++foundpair;
        if (!add<7>(p.a))
            continue;
        ++full;
        I de = principal_minor(g);
        if (!allowed_det(de))
            continue;
        if (!de)
            ++sing;
        ++good;
        {
            out << sroot;
            for (int i = 1; i <= 7; i++)
                out << " " << T[chosen[i]].z;
            out << " " << T[p.b].z << " " << de << "\n";
        }
    }
}
// The h=1 case has two matched pairs left. Pick a remaining point. One
// of the pairs must cover it. Orient that pair so that u contains the point.
// Both pairs must cover every point of multiplicity two.
void last4(const Bits &prev, int t, M one, M two) {
    Bits b;
    M sat = initial & ~one & ~R[sroot].mask;
    auto &ba = blocked[0][sat & 511], &bb = blocked[1][(sat >> 9) & 511];
    auto &bc = blocked[2][(sat >> 18) & 511], &bd = blocked[3][sat >> 27];
    for (int j = 0; j < bsz; j++)
        b.b[j] = prev.b[j] & compat[t].b[j] & ~(ba.b[j] | bb.b[j] | bc.b[j] | bd.b[j]);

    M x = one & ~two;

    if (!x)
        x = one;
    int pivot = -1;
    for (int y : pivots)
        if (x >> y & 1) {
            pivot = y;
            break;
        }
    require(pivot >= 0);
    auto &pivotBits = contains[pivot];
    for (int i = 0; i < bsz; i++) {
        M m = b.b[i] & pivotBits.b[i];
        while (m) {
            int u = i * 64 + countr_zero(m);
            m &= m - 1;
            if (T[u].mask & ~one)
                continue;
            tested[5]++;
            if (!add<5>(u))
                continue;
            accepted[5]++;
            M rem = one & ~T[u].mask;
            M must = two & ~T[u].mask;
            int p = must ? countr_zero(must) : -1;
            for (int j = 0; j < bsz; j++) {
                M k = b.b[j] & mate[u].b[j];
                if (p >= 0)
                    k &= contains[p].b[j];
                while (k) {
                    int v = j * 64 + countr_zero(k);
                    k &= k - 1;
                    M a = T[v].mask;
                    if ((must & ~a))
                        continue;
                    M last = (rem & ~a) | two;
                    if (!might(last))
                        continue;
                    tested[6]++;
                    if (!add<6>(v, true))
                        continue;
                    accepted[6]++;
                    complete(last, &b);
                }
            }
        }
    }
}
// one and two mark outstanding counts of at least one and exactly two.
// left indexes isolated points whose unique far partners are still missing.
template <int d, int nfree> void rec(const Bits &in, M one, M two, int left) {
    int best = -1, score = 100000;
    for (int a = left; a; a &= a - 1) {
        int i = countr_zero((unsigned)a);
        int c = 0;
        for (int j = si[i]; j < ei[i]; j++)
            c += popcount(in.b[j]);
        if (c < score) {
            best = i;
            score = c;
        }
    }
    if (!score)
        return;
    for (int j = si[best]; j < ei[best]; j++) {
        M w = in.b[j];
        while (w) {
            int t = j * 64 + countr_zero(w);
            w &= w - 1;
            auto a = T[t].mask;
            if (a & ~one)
                continue;
            if constexpr (d == 6) {
                if ((two & ~a) || !might(one & ~(a & ~two)))
                    continue;
            }
            tested[d]++;
            if (!add<d>(t))
                continue;
            accepted[d]++;
            M next = one & ~(a & ~two);
            M rest = two & ~a;
            Bits b;
            if constexpr (d < nfree) {
                M extra = a & ~two & ~R[sroot].mask;
                auto &ba = blocked[0][extra & 511], &bb = blocked[1][(extra >> 9) & 511];
                auto &bc = blocked[2][(extra >> 18) & 511], &bd = blocked[3][extra >> 27];
                for (int i = 0; i < sz; i++)
                    b.b[i] = in.b[i] & compat[t].b[i] & ~(ba.b[i] | bb.b[i] | bc.b[i] | bd.b[i]);
                rec<d + 1, nfree>(b, next, rest, left ^ (1 << best));
            } else {
                if constexpr (d == 6) {

                    for (int i = 0; i < bsz; i++)
                        b.b[i] = in.b[i] & compat[t].b[i];
                    complete(next, &b);
                } else if constexpr (d == 4) {
                    last4(in, t, next, rest);
                }
            }
        }
    }
}
void search(int s) {
    sroot = s;
    auto &root = R[s];
    initial = (~root.d2) & ((1ULL << D) - 1);
    dups = (~root.d1) & ((1ULL << D) - 1);
    Bits all{};
    int a = 0;
    vector<int> order;
    for (int j : root.r)
        if (initial >> j & 1)
            order.push_back(j);
    unpaired = order.size();
    require(unpaired == 4 || unpaired == 6);
    auto place = [&](int t) {
        require(ns < N);
        T[ns].mask = R[t].mask;
        T[ns].z = t;
        T[ns].g = gram(s, t) - F;
        copy_n(R[t].r, 6, T[ns].v);
        copy_n(R[t].dot, 36, T[ns].dot);
        all.set(ns);
        for (int v : R[t].r)
            contains[v].set(ns);
        ns++;
    };
    auto valid = [&](int t) {
        return (R[t].q >= root.q || R[t].h >= 2) && edge(s, t) && psd(s, t, gram(s, t) - F);
    };
    for (int t = 0; t < n; t++)
        if (!(R[t].mask & root.mask) && valid(t))
            place(t);
    b0 = ns;
    bsz = (ns + 63) / 64;
    ns = bsz * 64;
    for (int v : order) {
        si[a] = ns / 64;
        for (int t = 0; t < n; t++)
            if (R[t].mask >> v & 1 && valid(t))
                place(t);
        ei[a] = (ns + 63) / 64;
        ns = ei[a] * 64;
        ++a;
    }
    sz = ns / 64;
    require(ns <= N && sz <= BW);
    fill_n(heads, H, -1);
    for (int i = 0; i < ns; i++)
        if (all.get(i)) {
            int r = T[i].z;
            for (int j = 0; j < i; j++)
                if (all.get(j)) {
                    int y = T[j].z;
                    int common = popcount(R[r].mask & R[y].mask);
                    if (common > 1)
                        continue;
                    int gj = gram(r, y);
                    if ((i >= b0 || unpaired == 4) && psd3(s, r, y, T[i].g, T[j].g, gj)) {
                        compat[i].set(j);
                        compat[j].set(i);
                    }
                    if (i < b0 && !common && edge(r, y) && psd3(s, r, y, T[i].g, T[j].g, gj - F)) {
                        mate[i].set(j);
                        mate[j].set(i);
                        M u = T[i].mask | T[j].mask;
                        int b = hashm(u);
                        int h = bh(u);
                        bloom[h >> 6] |= M(1) << (h & 63);
                        int l = heads[b];
                        heads[b] = int(pairs_by_union.size());
                        pairs_by_union.push_back({u, i, j, l});
                    }
                }
        }
    for (int i = 0; i < 36; i++) {
        pivots[i] = i;
        for (int j = 0; j < bsz; j++)
            bycount[i] += popcount(contains[i].b[j]);
    }
    sort(pivots, pivots + 36,
         [](int i, int j) { return make_pair(bycount[i], i) < make_pair(bycount[j], j); });
    for (int k = 0; k < 4; k++)
        for (int i = 1; i < 512; i++) {
            auto &u = blocked[k][i & (i - 1)], &v = blocked[k][i];
            auto &w = contains[k * 9 + countr_zero(unsigned(i))];
            for (int j = 0; j < sz; j++)
                v.b[j] = u.b[j] | w.b[j];
        }
    g[0][0] = root.q;
    tri.set(0, I(root.q) * Scale + Add);
    if (a == 4)
        rec<1, 4>(all, initial, dups, (1 << a) - 1);
    else
        rec<1, 6>(all, initial, dups, (1 << a) - 1);
    out.close();
    require(bool(out));
    // Machine-readable, deterministic counters. Write only on successful completion.
    cout << s << ' ' << root.q << ' ' << root.h << ' ' << ns << ' ' << pairs_by_union.size();
    for (int i = 1; i <= 6; i++)
        cout << ' ' << tested[i] << ' ' << accepted[i];
    cout << ' ' << countL << ' ' << foundpair << ' ' << full << ' ' << good << ' ' << sing << '\n';
    cout.flush();
    require(bool(cout));
}
int main(int argc, char **argv) {
    if (argc != 4) {
        cerr << "usage: search table centre_index candidates_file\n";
        return 2;
    }
    init(argv[1]);
    int i = stoi(argv[2]);
    require(0 <= i && i < k);
    out.open(argv[3]);
    require(bool(out));
    search(reps[i]);
}
