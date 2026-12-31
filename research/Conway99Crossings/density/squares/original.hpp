// Optional full-coordinate check for a rejected quadratic form. It uses
// the actual adjacency lists, with none of the signed-permutation tables.
#pragma once

#include "geometry.hpp"

namespace squares {
using Integer = std::int64_t;
inline void original(const Pattern& p, const Board& old, const Choice* last,
                     int t, int k, const Integer* z, Bits extra, Integer q) {
    Board y;
    const Board* graph = &old;
    if (!extra) {
        old.append(y,t-1,last);
        graph = &y;
    }
    // Use 30 times the witness for A+4I and 8 times the witness for 3I-A+J/9.
    Integer values[size]{}, s[7]{};
    int b[7]{};
    Integer w = z[3*t];
    for (int i = 0; i < t; ++i) {
        auto e = p.edges[i];
        auto u = z + 3*i;
        s[e.a] += u[0];
        s[e.b] += u[1];
        for (int j = 0; j < 4; ++j) {
            Integer a = j%2 ? -1 : 1, c = j/2 ? -1 : 1;
            values[4*i+j] = (k == 1 ? 15 : 4)*(a*u[0] + c*u[1] + a*c*u[2]);
        }
    }
    for (int j = base; j < centre; ++j) if (extra & bit(j)) {
        b[(j-base)/2] = 1;
        s[(j-base)/2] += (j%2 ? -w : w);
    }
    for (int i = 0; i < 7; ++i) {
        Integer a = k == 1 ? -(6*b[i]+4)*w : (4*b[i]-1)*w;
        Integer c = k == 1 ? -10*s[i] : 2*s[i];
        values[base+2*i] = a + c;
        values[base+2*i+1] = a - c;
    }
    values[centre] = k == 1 ? 20*w : 0;
    Integer x = k == 1 ? 60*w : 16*w;
    Integer inner = 0, norm = x*x, sum = x;
    for (Bits g = active(t); g; g &= g-1) {
        int i = first(g);
        sum += values[i];
        norm += values[i]*values[i];
        Integer neighbours = (extra & bit(i)) ? 2*x : 0;
        for (Bits h = graph->adj[i]; h; h &= h-1) neighbours += values[first(h)];
        inner += neighbours*values[i];
    }
    if (k == 1 ? 4*norm+inner != 300*q : 9*(3*norm-inner)+sum*sum != 288*q)
        throw std::logic_error("direct quadratic form mismatch");
}
} // namespace squares
