// The only spectral rejection in this file is an exact negative integer
// quadratic form. Floating point arithmetic merely proposes test vectors.
#pragma once

#include "original.hpp"
#include <bitset>
#include <cmath>

namespace squares {
constexpr int dim = 3*limit;
constexpr int character(int x, int r) {
    return std::popcount(unsigned(x & (r+1))) % 2 ? -1 : 1;
}
using Flips = std::bitset<128>;
struct Match {
    int axis[3]{}, sign[3]{};
    Flips fix, smaller;
    void setup(Pair from, Pair to, const int* perm) {
        // Pull a character back through the inverse matching. The three
        // balanced sign patterns up to sign are the three characters.
        for (int a = 0; a < 3; ++a) {
            for (int b = 0; b < 3; ++b) {
                int dot = 0;
                for (int x = 0; x < 4; ++x) dot += character(x,a)*character(perm[x],b);
                if (dot) {
                    if (std::abs(dot) != 4) throw std::logic_error("not a signed permutation");
                    axis[a] = b;
                    sign[a] = dot/4;
                }
            }
            if (!sign[a]) throw std::logic_error("missing character");
        }
        for (int h = 0; h < 128; ++h) {
            auto shift = [h](Pair e) { return ((h >> e.a)&1) + 2*((h >> e.b)&1); };
            int a = shift(from), b = shift(to);
            if ((perm[a]^b) < perm[0]) smaller.set(h);
            bool fixed = true;
            for (int x = 0; x < 4; ++x) if ((perm[x^a]^b) != perm[x]) fixed = false;
            if (fixed) fix.set(h);
        }
    }
};

struct MatchingTable {
    Match data[limit][limit][24];
    int index[256]{};
    explicit MatchingTable(const Pattern& p) {
        int perm[4]{0,1,2,3}, id = 0;
        std::fill_n(index,256,-1);
        do {
            int code = 0;
            for (int x = 0; x < 4; ++x) code |= perm[x] << (2*x);
            index[code] = id;
            for (int i = 0; i < p.n; ++i) for (int j = 0; j < i; ++j)
                if (p.free_of[i] & bit(j)) data[i][j][id].setup(p.edges[i],p.edges[j],perm);
            ++id;
        } while (std::next_permutation(perm,perm+4));
    }
    const Match& lookup(int t, int j, const Choice* c) const {
        int code = 0;
        for (int x = 0; x < 4; ++x)
            code |= (first(c[x].row & square(j)) % 4) << (2*x);
        int i = index[code];
        if (i < 0) throw std::logic_error("non-bijective matching");
        return data[t][j][i];
    }
};

struct Sparse {
    int count = 0, indices[limit]{};
    double values[limit]{};
    void add(int i, double a) {
        indices[count] = i;
        values[count++] = a;
    }
    double dot(const double* w) const {
        double s = 0;
        for (int j = 0; j < count; ++j) s += values[j]*w[indices[j]];
        return s;
    }
};

struct Inverse {
    alignas(64) double a[dim][32]{};
};

class Forms {
    const Pattern& p;
    const bool audit;
    const Board* previous = nullptr;
    const Choice* adding = nullptr;
    // k = +1 for A+4I, k = -1 for 3I-A+J/9.
    Inverse inverse[limit+1][2]{};
    static constexpr double shift = 1.e-4;
    const Match* maps[limit][limit]{};

    // Independently evaluate the original form after clearing denominators.
    // All arithmetic from z onward is signed 64-bit integer arithmetic.
    bool negative(int t, int k, const double* vector, Bits extra = 0) const {
        using I = std::int64_t;
        int n = 3*t + (extra != 0);
        double peak = 0;
        for (int i = 0; i < n; ++i) peak = std::max(peak,std::abs(vector[i]));
        if (!std::isfinite(peak) || peak <= 0) throw std::logic_error("invalid vector");
        I z[dim+1]{}, s[7]{}, side = 0, parity = 0, cross = 0;
        for (int i = 0; i < n; ++i) {
            double w = std::round((vector[i]/peak)*1000000.);
            if (!(std::abs(w) <= 1000000)) throw std::logic_error("rounding");
            z[i] = I(w);
        }
        for (int i = 0; i < t; ++i) {
            auto u = z + 3*i;
            for (int a = 0; a < 2; ++a) {
                side += u[a]*u[a];
                s[p.edges[i][a]] += u[a];
            }
            parity += u[2]*u[2];
            for (Bits h = p.free_of[i] & (bit(i)-1); h; h &= h-1) {
                int j = first(h);
                const Match& m = *maps[i][j];
                for (int a = 0; a < 3; ++a) cross += m.sign[a]*u[a]*z[3*j+m.axis[a]];
            }
        }
        I w = z[3*t];
        for (Bits h = extra; h; h &= h-1) {
            int j = first(h);
            if (j >= base) s[(j-base)/2] += (j%2 ? -w : w);
            else for (int r = 0; r < 3; ++r)
                cross += character(j%4,r)*w*z[3*(j/4)+r];
        }
        I sum = 0;
        for (I a : s) sum += a*a;
        I q = k == 1 ? 12*side +  6*parity + 6*cross - 2*sum + 44*w*w
                     :  6*side + 10*parity - 4*cross -   sum + 22*w*w;
        if (q >= 0) throw std::logic_error("no negative integer witness");
        if (audit) original(p,*previous,adding,t,k,z,extra,q);
        return true;
    }

    // Border the matrix by the three square contrasts. Cholesky
    // factorization of the 3 by 3 Schur complement updates the inverse.
    bool border(int t, int k) {
        int n = 3*t;
        const auto& old = inverse[t][k==1].a;
        auto& next = inverse[t+1][k==1].a;
        Sparse col[3];
        for (int j = 0; j < t; ++j) {
            if (p.free_of[t] & bit(j)) {
                const Match& m = *maps[t][j];
                for (int a = 0; a < 3; ++a) col[a].add(3*j + m.axis[a],k*m.sign[a]);
            } else {
                for (int a = 0; a < 2; ++a) for (int b = 0; b < 2; ++b)
                    if (p.edges[t][a] == p.edges[j][b])
                        col[a].add(3*j+b,k==1 ? -2./3 : -0.5);
            }
        }
        alignas(64) double c[3][32]{}, d[3][32]{};
        double h[3][3]{};
        h[0][0] = h[1][1] = (k==1 ? 10./3 : 2.5) + shift;
        h[2][2] = (k==1 ? 2. : 5.) + shift;
        for (int i = 0; i < 3; ++i) {
            for (int l = 0; l < col[i].count; ++l) {
                int a = col[i].indices[l];
                double w = col[i].values[l];
                for (int j = 0; j < n; ++j) c[i][j] += old[a][j]*w;
            }
            for (int j = 0; j <= i; ++j) {
                double pivot = h[i][j]-col[j].dot(c[i]);
                for (int a = 0; a < j; ++a) pivot -= h[i][a]*h[j][a];
                if (i != j) {
                    h[i][j] = pivot*h[j][j];
                } else if (pivot > 0) {
                    h[i][j] = 1./std::sqrt(pivot);
                } else {
                    double v[dim]{};
                    v[n+i] = 1;
                    for (int a = i-1; a >= 0; --a) {
                        double b = 0;
                        for (int l = a+1; l <= i; ++l) b -= v[n+l]*h[l][a];
                        v[n+a] = b*h[a][a];
                    }
                    for (int a = 0; a <= i; ++a)
                        for (int l = 0; l < n; ++l) v[l] -= v[n+a]*c[a][l];
                    return !negative(t+1,k,v);
                }
            }
        }
        for (int i = 0; i < 3; ++i) {
            c[i][n+i] = -1.;
            for (int j = 0; j < n+3; ++j) {
                double x = c[i][j];
                for (int a = 0; a < i; ++a) x -= h[i][a]*d[a][j];
                d[i][j] = x*h[i][i];
            }
        }
        for (int i = 0; i < n+3; ++i) for (int j = 0; j < n+3; ++j) {
            double x = i < n && j < n ? old[i][j] : 0;
            next[i][j] = x + d[0][i]*d[0][j] + d[1][i]*d[1][j] + d[2][i]*d[2][j];
        }
        return true;
    }

public:
    explicit Forms(const Pattern& graph, bool check) : p(graph), audit(check) {}

    bool append(int t, const Plan& plan, const MatchingTable& tab,
                const Choice* c, Flips& group, const Board& old) {
        previous = &old;
        adding = c;
        for (int r = 0; r < plan.count; ++r) {
            int j = plan.order[r];
            const Match& m = tab.lookup(t,j,c);
            if ((group & m.smaller).any()) return false;
            group &= m.fix;
            maps[t][j] = &m;
        }
        return border(t,1) && border(t,-1);
    }

    // Optional extra coordinate 2 times the indicator of one unused corner.
    bool project(int t, Bits row, int k, const Board& graph) {
        previous = &graph;
        adding = nullptr;
        int n = 3*t;
        const auto& a = inverse[t][k==1].a;
        double f[dim]{}, v[dim+1]{};
        for (int i = 0; i < t; ++i) {
            Bits h = (row >> (4*i)) & 15;
            if (h) {
                int x = first(h);
                for (int j = 0; j < 3; ++j) f[3*i+j] = k*character(x,j);
            } else for (int b = 0; b < 2; ++b) {
                int j = int((row >> (base + 2*p.edges[i][b])) & 3);
                if (j) f[3*i+b] = (k==1 ? -2./3 : -0.5)*(j==1 ? 1 : -1);
            }
        }
        double q = 0;
        for (int i = 0; i < n; ++i) if (f[i] != 0)
            for (int j = 0; j < n; ++j) v[j] -= a[i][j]*f[i];
        for (int j = 0; j < n; ++j) q -= f[j]*v[j];
        v[n] = 1;
        if (q > (k==1 ? 40./3 : 10.) + shift) return !negative(t,k,v,row);
        return true;
    }
};
} // namespace squares
