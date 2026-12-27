// Shared input and exact arithmetic for the two separate star passes.
// A fresh process reads one table from prepare.py. Vertex and row numbers start at zero.
#pragma once
#include <algorithm>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <tuple>
#include <vector>

namespace prism {
using namespace std;
using I = int64_t;
using M = uint64_t;
using W = __int128_t;
constexpr int D = 36, F = 973080, C = 324360;
constexpr I DEN = 243LL * F * F; // 9 det(H/9), H the 36 by 36 principal block of K
constexpr int MX = 30000;
int n, k, cc[D], U[D][D], Q[D][D], P[D][D], reps[2000];

void require(bool b) {
    if (!b) {
        cerr << "Invalid input, capacity exceeded or arithmetic check failed\n";
        exit(2);
    }
}

struct Row {
    int r[6], q, cls;
    int dot[D];
    M mask, d1, d2; // support, closed prism contact count >= 1 and >= 2
    int h;
    int sum(const int *v) const {
        return v[r[0]] + v[r[1]] + v[r[2]] + v[r[3]] + v[r[4]] + v[r[5]];
    }
};
Row R[MX];

void init(const string &file) {
    ifstream in(file);
    int ng = 0;
    in >> n >> k >> ng;
    require((n == 28728 && k == 846 && ng == 36) || (n == 28416 && k == 1227 && ng == 24));
    for (int &x : cc)
        in >> x;
    for (auto mat : {U, Q, P})
        for (int i = 0; i < D; i++)
            for (int &x : mat[i])
                in >> x;
    require(bool(in));
    for (int i = 0; i < D; i++)
        for (int j = 0; j < D; j++) {
            require(abs(I(U[i][j])) <= 875000 && U[i][j] == U[j][i]);
            require(0 <= Q[i][j] && Q[i][j] <= 10 && Q[i][j] == Q[j][i]);
            require((P[i][j] == 0 || P[i][j] == 1) && P[i][j] == P[j][i]);
        }
    // The permutation rows are also checked by the independent replay.
    for (int i = 0; i < ng * D; i++) {
        int v;
        in >> v;
    }
    for (int t = 0; t < n; t++) {
        auto &a = R[t];
        in >> a.q >> a.cls;
        for (int &x : a.r) {
            in >> x;
            require(bool(in) && 0 <= x && x < D);
            a.mask |= M(1) << x;
        }
        require(popcount(a.mask) == 6 && is_sorted(a.r, a.r + 6));
        for (int x = 0; x < D; x++) {
            a.dot[x] = a.sum(U[x]);
            int v = a.sum(P[x]) + int(a.mask >> x & 1);
            require(v <= 2);
            a.d1 |= M(v > 0) << x;
            a.d2 |= M(v == 2) << x;
        }
        a.h = popcount(a.mask & a.d2) / 2;
        require(0 < a.q && a.q <= 1400000 && a.q == 10 * C - a.sum(a.dot));
        require(t == 0 || R[t - 1].q <= a.q);
    }
    for (int i = 0; i < k; i++) {
        in >> reps[i];
        require(bool(in) && 0 <= reps[i] && reps[i] < n && R[reps[i]].cls == i);
    }
    string token;
    require(!(in >> token));
}

// Off-diagonal residual Gram numerator before subtracting F for an edge.
inline int gram(int x, int y) {
    return C - R[y].sum(R[x].dot);
}
inline bool edge(int x, int y) {
    auto &a = R[x], &b = R[y];
    return !(a.mask & b.d2) && !(b.mask & a.d2) && popcount(a.mask & b.mask) <= 1;
}
inline bool psd(int x, int y, int g) {
    return I(R[x].q) * R[y].q >= I(g) * g;
}

// Integer square root. Floating point supplies a guess only.
inline I root(I x) {
    require(x >= 0);
    I y = I(sqrt(double(x)));
    require(y >= 0 && y <= 3037000500LL);
    while (W(y) * y > x)
        --y;
    while (W(y + 1) * (y + 1) <= x)
        ++y;
    return y;
}
inline bool square(I x) {
    if ((x & 3) >= 2)
        return false;
    I y = root(x);
    return y * y == x;
}
inline bool allowed_det(I x) {
    return x >= 0 && (square(x) || (x % 7 == 0 && square(x / 7)));
}

// Fraction-free elimination of DEN times the rational residual matrix.
// Every quantity returned is DEN times a minor, including non-principal ones.
inline I minor_step(I a, I b, I c, I d, I prev) {
    W u = W(a) * b - W(c) * d;
    I z = I(u / prev);
    require(W(z) * prev == u);
    return z;
}
} // namespace prism
