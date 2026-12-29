// Necessary conditions for eleven or more repetitions when the degrees are
// 2222446. Use the ten columns in the order in opposite_edges() below.
#pragma once

#include "blocks.hpp"

namespace grids {
inline std::vector<int> opposite_edges() {
    std::vector<int> f;
    for (int t : {13,14,25,26,34,35,36,45,46,56}) {
        auto it = std::find(pairs.begin(),pairs.end(),Pair{t/10,t%10});
        if (it == pairs.end()) throw std::logic_error("edge name");
        f.push_back(int(it-pairs.begin()));
    }
    return f;
}

inline bool opposite_block(int e, const Block& block, int column) {
    // Six pairs must have two disjoint diagonal edges.
    if ((column >= 0 && column <= 4) || column == 9)
        for (const Row& r : block) if (r[column] != 1) return false;
    auto negative = [&](int j) {
        return std::count_if(block.begin(),block.end(),[j](const Row& r) {return r[j]<0;});
    };
    if (pairs[e] == Pair{0,1})
        return negative(2)>=2 && negative(3)>=2 && negative(9)>=2;
    if (pairs[e] == Pair{0,2})
        return negative(0)>=2 && negative(1)>=2 && negative(4)>=1;
    return true;
}
}  // namespace grids
