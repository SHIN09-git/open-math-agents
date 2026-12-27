// Exact checks on every record forwarded by search.cpp, including all singular cases.
#include "prism.hpp"
#include <array>
#include <sstream>
using namespace prism;

namespace {
using Star = array<int, 9>;

// The first entry is the centre; the following d vertices meet its six-set.
// The last 8-d entries are consecutive matched pairs.
bool joined(int i, int j, int d) {
    if (i > j)
        swap(i, j);
    return i != j && (i == 0 || (i > d && i % 2 == 1 && j == i + 1));
}

void check_star(const Star &t, int centre) {
    require(t[0] == centre);
    for (int v : t)
        require(0 <= v && v < n);
    int d = 6 - 2 * R[centre].h;
    require(d == 4 || d == 6);
    int need[D];
    for (int v = 0; v < D; v++)
        need[v] = 2 - int(R[centre].mask >> v & 1) - R[centre].sum(P[v]);
    for (int j = 1; j <= 8; j++) {
        int y = t[j];
        require(R[y].h >= 2 || R[y].q >= R[centre].q);
        require(popcount(R[y].mask & R[centre].mask) == int(j <= d));
        for (int v : R[y].r)
            --need[v];
        for (int i = 0; i < j; i++) {
            int x = t[i];
            require(x != y);
            if (joined(i, j, d))
                require(edge(x, y));
            if (i > 0)
                require(popcount(R[x].mask & R[y].mask) + int(joined(i, j, d)) <= 1);
        }
    }
    for (int v : need)
        require(v == 0);
}

// Symmetric elimination with zero-pivot checks. A skipped pivot must have
// zero remaining column. The same check is imposed on each proposed extension.
struct Reduced {
    I a[8][8], before[8], minor;
    int rank;
    bool reduce(const Star &t) {
        int d = 6 - 2 * R[t[0]].h;
        for (int i = 0; i < 8; i++)
            for (int j = 0; j <= i; j++)
                a[i][j] = (DEN / F) *
                          I(i == j ? R[t[i]].q : gram(t[i], t[j]) - (joined(i, j, d) ? F : 0));
        minor = DEN;
        rank = 0;
        for (int k = 0; k < 8; k++) {
            before[k] = minor;
            I p = a[k][k];
            if (p < 0)
                return false;
            if (!p) {
                for (int i = k + 1; i < 8; i++)
                    if (a[i][k])
                        return false;
                continue;
            }
            for (int i = k + 1; i < 8; i++)
                for (int j = k + 1; j <= i; j++)
                    a[i][j] = minor_step(p, a[i][j], a[i][k], a[j][k], minor);
            minor = p;
            ++rank;
        }
        return true;
    }
    bool extend(const Star &t, int x) const {
        I g[8], q = (DEN / F) * I(R[x].q);
        // x has no edges to any of the nine star vertices.
        for (int i = 0; i < 8; i++)
            g[i] = (DEN / F) * I(gram(t[i], x));
        for (int k = 0; k < 8; k++) {
            I p = a[k][k];
            if (p == 0) {
                if (g[k])
                    return false;
                continue;
            }
            q = minor_step(p, q, g[k], g[k], before[k]);
            if (q < 0)
                return false;
            for (int i = k + 1; i < 8; i++)
                g[i] = minor_step(p, g[i], a[i][k], g[k], before[k]);
        }
        // q is the scaled determinant after retaining the independent pivots and x.
        if (rank == 8)
            return q == 0;
        if (rank == 7)
            return allowed_det(q);
        return true;
    }
};

struct Slot {
    int i, j;
    vector<int> options;
};

vector<Slot> make_slots(int s) {
    vector<Slot> slots;
    for (int i : R[s].r)
        for (int j : R[s].r)
            if (i < j && Q[i][j] == 2) {
                Slot v{i, j, {}};
                M m = (M(1) << i) | (M(1) << j);
                for (int z = 0; z < n; z++)
                    if ((R[z].mask & R[s].mask) == m && psd(s, z, gram(s, z)))
                        v.options.push_back(z);
                slots.push_back(v);
            }
    sort(slots.begin(), slots.end(), [](const Slot &a, const Slot &b) {
        return make_tuple(a.options.size(), a.i, a.j) < make_tuple(b.options.size(), b.i, b.j);
    });
    require(!slots.empty() && slots.size() <= 12);
    return slots;
}

bool can_share(int x, int y) {
    M m = R[x].mask & R[y].mask;
    int c = popcount(m);
    if (c > 2)
        return false;
    if (c < 2)
        return true;
    int i = countr_zero(m), j = countr_zero(m & (m - 1));
    return Q[i][j] == 2;
}

struct Counts {
    I rows = 0, rejected = 0, ranks[9] = {}, tests = 0, passed[12] = {}, survivors = 0;
    bool admissible(const Star &t, I de, const vector<Slot> &slots) {
        ++rows;
        Reduced r;
        if (!r.reduce(t)) {
            ++rejected;
            return false;
        }
        require(de == (r.rank == 8 ? r.minor : 0) && allowed_det(de));
        ++ranks[r.rank];
        int covered = 0;
        for (const auto &slot : slots) {
            bool found = false;
            for (int x : slot.options) {
                int i = 1;
                for (; i <= 8; i++) {
                    if (!can_share(t[i], x) || !psd(t[i], x, gram(t[i], x)))
                        break;
                }
                if (i <= 8)
                    continue;
                ++tests;
                if (r.extend(t, x)) {
                    found = true;
                    break;
                }
            }
            if (!found)
                return false;
            ++passed[covered++];
        }
        ++survivors;
        return true;
    }
};
} // namespace

int main(int argc, char **argv) {
    if (argc != 5) {
        cerr << "usage: extend table centre_index candidates_file survivors_file\n";
        return 2;
    }
    init(argv[1]);
    int id = stoi(argv[2]);
    require(0 <= id && id < k);
    int s = reps[id];
    auto slots = make_slots(s);
    ifstream in(argv[3]);
    ofstream out(argv[4]);
    require(bool(in) && bool(out));
    Counts c;
    string line;
    while (getline(in, line)) {
        istringstream row(line);
        Star t;
        I de;
        for (int &x : t)
            row >> x;
        row >> de;
        require(bool(row));
        string extra;
        require(!(row >> extra));
        check_star(t, s);
        if (c.admissible(t, de, slots))
            out << line << '\n';
    }
    require(in.eof() && !in.bad());
    out.close();
    require(bool(out));
    cout << s << ' ' << slots.size() << ' ' << c.rows << ' ' << c.rejected;
    for (auto x : c.ranks)
        cout << ' ' << x;
    cout << ' ' << c.tests;
    for (auto x : c.passed)
        cout << ' ' << x;
    cout << ' ' << c.survivors << '\n';
    cout.flush();
    require(bool(cout));
}
