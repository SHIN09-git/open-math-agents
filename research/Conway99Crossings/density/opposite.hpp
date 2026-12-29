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

// Test one corner at a time before the full block check. The repetition
// test can use just four columns. For ten grids take every column.
template<bool all_columns = false>
class Individual {
    static constexpr int ncol = all_columns ? width : 4;
    using Vec = std::array<int,ncol>;
    const Table& t;
    const std::array<int,21>& pos;

    static Vec project(const Row& r) {
        if constexpr (all_columns) return r;
        else return {r[0],r[2],r[4],r[5]};
    }
    static Vec add(Vec a, const Vec& b) {
        for (int j=0; j<ncol; ++j) a[j]+=b[j];
        return a;
    }
    static Vec minus(Vec a, const Vec& b) {
        for (int j=0; j<ncol; ++j) a[j]-=b[j];
        return a;
    }
    int demand(int e, int x, int h) const {
        int degree = e==h ? 2 : 1-overlap(e,h);
        return degree - (pos[h]<0 ? 0 : t[e][x][pos[h]]);
    }

    struct List {
        int size=0;
        Vec options[6];   // At most binomial(4,2) subsets of one fixed size.
        Vec low, high;
        void insert(Vec a) {
            for (int j=0; j<size; ++j) if (options[j]==a) return;
            options[size++]=a;
        }
    };

    bool possible(int e, int x) const {
        Vec target=project(t[e][x]);
        for (int& z : target) z*=-4;
        List sums[22];
        int n=0;
        for (int h=0; h<21; ++h) {
            int d=demand(e,x,h);
            if (!d) continue;
            unsigned pool=0;
            for (int j=0; j<4; ++j)
                if ((h!=e || x!=j) && demand(h,j,e)>0) pool|=1u<<j;
            if (d<0 || std::popcount(pool)<d) return false;
            List& list=sums[n];
            list.size=0;
            for (unsigned m=pool; m; m=(m-1)&pool) if (std::popcount(m)==d) {
                Vec a{};
                for (unsigned k=m; k; k&=k-1)
                    a=add(a,project(t[h][std::countr_zero(k)]));
                list.insert(a);
            }
            if (list.size==1) target=minus(target,list.options[0]);
            else ++n;
        }
        sums[n].low=sums[n].high=Vec{};
        for (int k=n-1; k>=0; --k) {
            List& list=sums[k];
            list.low=list.high=list.options[0];
            for (int h=1; h<list.size; ++h) for (int j=0; j<ncol; ++j) {
                list.low[j]=std::min(list.low[j],list.options[h][j]);
                list.high[j]=std::max(list.high[j],list.options[h][j]);
            }
            list.low=add(list.low,sums[k+1].low);
            list.high=add(list.high,sums[k+1].high);
        }
        auto visit=[&](auto&& self, int k, Vec goal)->bool {
            const List& list=sums[k];
            for (int j=0; j<ncol; ++j)
                if (goal[j]<list.low[j] || list.high[j]<goal[j]) return false;
            if (k==n) return true;
            for (int i=0; i<list.size; ++i)
                if (self(self,k+1,minus(goal,list.options[i]))) return true;
            return false;
        };
        return visit(visit,0,target);
    }

public:
    Individual(const Table& a, const std::array<int,21>& p) : t(a), pos(p) {}

    bool feasible() const {
        for (int e : {0,1,7,8,13,14,15,20,16,17,18,19,6,2,3,4,5,9,10,11,12})
            for (int x=0; x<4; ++x) if (!possible(e,x)) return false;
        return true;
    }
};
} // namespace grids
