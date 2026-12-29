// Cross-check the second stage directly on induced graphs, with a negative
// integral quadratic form as the final witness. No external libraries.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using B = uint64_t;
using Four = array<int, 4>;
using Graph = array<B, 51>;
using Record = array<int, 36>;
using Plan = array<int, 8>;
void expect(bool b, const char *s) {
    if (!b)
        throw runtime_error(s);
}
void add(Graph &a, int i, int j) {
    expect(i != j && !(a[i] >> j & 1), "invalid edge");
    a[i] |= B(1) << j;
    a[j] |= B(1) << i;
}
bool check(const Graph &a, int n, int start = 0) {
    for (int i = start; i < n; i++)
        for (int j = 0; j < i; j++)
            if (popcount(a[i] & a[j]) + int(a[i] >> j & 1) > 2)
                return false;
    return true;
}
void witness(const Graph &a) {
    for (B n : a)
        expect(popcount(n) <= 14, "degree bound");
    // Only the sign of the exact form certifies a rejection. A rescaled
    // iteration with 14I-A searches for a short integer vector.
    // |x_i| <= 10^6. With degree <= 14 the absolute quadratic sum
    // is at most 51 * 18 * 10^12, within signed 64-bit arithmetic.
    for (int seed = 0; seed < 51; seed++) {
        array<int64_t, 51> x{};
        x[seed] = 1000000;
        for (int r = 0; r < 512; r++) {
            int64_t q = 0, bound = 0;
            array<int64_t, 51> next{};
            for (int i = 0; i < 51; i++) {
                int64_t y = 0;
                for (B m = a[i]; m; m &= m - 1)
                    y += x[countr_zero(m)];
                q += x[i] * (4 * x[i] + y);
                next[i] = 14 * x[i] - y;
                bound = max(bound, abs(next[i]));
            }
            if (q < 0)
                return;
            if (!bound)
                break;
            for (int i = 0; i < 51; i++)
                x[i] = next[i] * 1000000 / bound;
        }
    }
    throw runtime_error("no negative integral witness");
}
vector<Four> perm;
int rows = 0, paired = 0, arrangements = 0, tests = 0;
struct Audit {
    Graph base{};
    Four triples[6];
    vector<Plan> pairings[6][6];
    array<Plan, 3> chosen;
    int count = 0;
    void read(const Record &r) {
        for (int i = 0; i < 12; i++)
            base[i] = r[i];
        for (int i = 0; i < 6; i++) {
            add(base, 18, 12 + i);
            if (i % 2 == 0)
                add(base, 12 + i, 13 + i);
        }
        for (int i = 0; i < 12; i++) {
            add(base, i, 12 + 2 * (i / 4) + (i / 2) % 2);
            add(base, i, 12 + 2 * ((i / 4 + 1) % 3) + i % 2);
        }
        expect(check(base, 19), "bad support");
        for (int i = 0; i < 6; i++)
            for (int j = 0; j < 4; j++)
                triples[i][j] = r[12 + 4 * i + j];
    }
    void square(Graph &a, int start, int p, int opp) {
        for (int i = 0; i < 4; i++) {
            for (unsigned t = triples[p][i]; t; t &= t - 1)
                add(a, start + i, countr_zero(t));
            for (int j = 0; j < i; j++)
                if ((i ^ j) != opp)
                    add(a, start + i, start + j);
        }
    }
    void combine(int p, int q) {
        // Each of the 12 corners is in one triple of each square. Every
        // two-block intersection is determined by the three permutations
        // coming from a contact, its opposite, and the matching.
        for (int k = 1; k <= 3; k++)
            for (int l = 1; l <= 3; l++)
                for (auto m : perm) {
                    bool ok = true;
                    for (int i = 0; i < 4 && ok; i++) {
                        int hist[4]{};
                        ++hist[m[i]];
                        ++hist[m[i ^ k]];
                        ++hist[m[i] ^ l];
                        for (int j = 0; j < 4; j++)
                            if (popcount(unsigned(triples[p][i] & triples[q][j])) != hist[j])
                                ok = false;
                    }
                    if (!ok)
                        continue;
                    Graph a = base;
                    square(a, 19, p, k);
                    square(a, 23, q, l);
                    for (int j = 0; j < 4; j++)
                        add(a, 19 + j, 23 + m[j]);
                    if (check(a, 27, 19))
                        pairings[p][q].push_back({p, q, k, l, m[0], m[1], m[2], m[3]});
                }
    }
    // Coordinates on each of the six squares. The first time a line is
    // encountered, number its two endpoints so cell 0 gets endpoint 0.
    array<array<int, 2>, 6> endpoints{};
    int opp[6]{};
    void attach(int square_id, int active, const Graph &a) {
        if (square_id == 6) {
            expect(check(a, 51), "inconsistent labels");
            tests++;
            witness(a);
            return;
        }
        int i = endpoints[square_id][0], j = endpoints[square_id][1];
        for (auto layout : perm) {
            if ((layout[0] ^ layout[opp[square_id]]) != 3)
                continue;
            if (!(active >> i & 1) && (layout[0] & 1))
                continue;
            if (!(active >> j & 1) && (layout[0] & 2))
                continue;
            Graph b = a;
            for (int h = 0; h < 4; h++) {
                int z = 19 + 4 * square_id + h;
                add(b, z, 43 + 2 * i + layout[h] % 2);
                add(b, z, 43 + 2 * j + layout[h] / 2);
            }
            bool ok = true;
            // Endpoints get new neighbours and some cells acquire a shared
            // endpoint. Existing counts only increase.
            for (int y : {43 + 2 * i, 44 + 2 * i, 43 + 2 * j, 44 + 2 * j}) {
                for (int x = 0; x < 12; x++)
                    if (popcount(b[x] & b[y]) > 2)
                        ok = false;
            }
            if (!ok)
                continue;
            if (square_id == 5 && !check(b, 51))
                continue;
            attach(square_id + 1, active | (1 << i) | (1 << j), b);
        }
    }
    void labels() {
        ++count;
        Graph a = base;
        for (int i = 0; i < 4; i++) {
            add(a, 18, 43 + 2 * i);
            add(a, 18, 44 + 2 * i);
            add(a, 43 + 2 * i, 44 + 2 * i);
        }
        for (int i = 0; i < 3; i++) {
            auto &u = chosen[i];
            int p = u[0], q = u[1];
            opp[p] = u[2];
            opp[q] = u[3];
            square(a, 19 + 4 * p, p, u[2]);
            square(a, 19 + 4 * q, q, u[3]);
            for (int j = 0; j < 4; j++)
                add(a, 19 + 4 * p + j, 19 + 4 * q + u[4 + j]);
        }
        // First opposite pair 01/23. Second 02/13. Both choices for 03/12.
        endpoints[chosen[0][0]] = {0, 1};
        endpoints[chosen[0][1]] = {2, 3};
        endpoints[chosen[1][0]] = {0, 2};
        endpoints[chosen[1][1]] = {1, 3};
        for (int t : {0, 1}) {
            endpoints[chosen[2][t]] = {0, 3};
            endpoints[chosen[2][1 - t]] = {1, 2};
            attach(0, 0, a);
        }
    }
    void select(int depth, unsigned left) {
        if (!left) {
            labels();
            return;
        }
        int p = countr_zero(left);
        left ^= 1u << p;
        for (unsigned h = left; h; h &= h - 1) {
            int q = countr_zero(h);
            for (const Plan &plan : pairings[p][q]) {
                chosen.at(depth) = plan;
                select(depth + 1, left ^ (1u << q));
            }
        }
    }
    void run() {
        for (int i = 0; i < 6; i++)
            for (int j = i + 1; j < 6; j++)
                combine(i, j);
        select(0, 63);
        paired += count > 0;
        arrangements += count;
    }
};
int main() {
    Four u = {0, 1, 2, 3};
    do {
        perm.push_back(u);
    } while (next_permutation(u.begin(), u.end()));
    string line;
    bool done = false;
    while (getline(cin, line)) {
        if (line.starts_with("END ")) {
            expect(line == "END 483041 10544 10146732 312 2696", "trailer");
            done = true;
            break;
        }
        istringstream in(line);
        Record d{};
        for (int &i : d)
            expect(bool(in >> i), "bad record");
        in >> ws;
        expect(in.eof(), "trailing fields");
        for (int i = 0; i < 36; i++)
            expect(d[i] > 0 && d[i] < 4096 && popcount(unsigned(d[i])) == (i < 12 ? 2 : 3),
                   "bad mask");
        Audit test;
        test.read(d);
        test.run();
        rows++;
    }
    expect(done && !getline(cin, line), "truncated or extra input");
    cout << rows << " covers, " << paired << " paired, " << arrangements << " matchings, " << tests
         << " negative forms" << endl;
    expect(rows == 2696 && paired == 107 && arrangements == 432 && tests == 192, "replay counts");
}
