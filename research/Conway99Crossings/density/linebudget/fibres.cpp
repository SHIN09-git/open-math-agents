// Exhaustive three-fibre check. Relabelling within the first fibre
// preserves its fixed partition (01)(23)... and acts in all three fibres.
#include "charges.hpp"
#include <bit>
#include <cstdint>
#include <set>
#include <vector>

using namespace budget;

namespace {
using Perm = std::array<int,8>;
struct Flag {
    unsigned mask = 0;
    int local = 0;
    int value = 0;
};
using Fibre = std::array<Flag,5>;

class CheckLine {
    const Charges& table;
    const int d, r, n;
    Perm first{}, id{};
    std::vector<Perm> mates, group, walks;
    std::set<int> used;
    std::uint64_t trials = 0, accepted = 0, assignments = 0;
    int minimum = 100000000;

    // Pull a mate pair in this fibre to both other fibres. Along a
    // positively oriented full turn its two points move by w.
    bool read(Fibre& out, const Perm& own, const Perm& left, const Perm& right,
              const Perm& to_left, const Perm& to_right, const Perm& w) {
        int t = 0, sum = 0;
        for (int x = 0; x < n; ++x) if (x < own[x]) {
            int y = own[x];
            int s = (left[to_left[x]] == to_left[y]) + (right[to_right[x]] == to_right[y]);
            int a = (w[x] == x) + (w[y] == y);
            int h = (w[x] == y) + (w[y] == x);
            if (s+a+h > 2 || (h && s+a)) return false;
            out[t++] = {(1u << x) | (1u << y), 100*s+10*a+h, 0};
            sum += 100*s+10*a+h;
        }
        check(t == r,"bad matching");
        out[r] = {0,999,0}; // no marked line at this point
        for (int k = 0; k <= r; ++k) {
            out[k].local += 1000*sum;
        }
        return true;
    }

    void compare(const Perm& b, const Perm& c, const Perm& w) {
        ++trials;
        Fibre a0{}, a1{}, a2{};
        Perm inv{};
        for (int i = 0; i < n; ++i) inv[w[i]] = i;
        if (!read(a0,first,b,c,id,id,w) || !read(a1,b,first,c,id,w,w) ||
            !read(a2,c,first,b,id,inv,w)) return;
        ++accepted;
        for (Fibre* part : {&a0,&a1,&a2}) for (int i = 0; i <= r; ++i) {
            Flag& flag = (*part)[i];
            used.insert(flag.local);
            flag.value = table.fee[d].at(flag.local);
        }
        for (int y = 0; y <= r; ++y) {
            unsigned image = 0;
            for (int i = 0; i < n; ++i)
                if ((a1[y].mask >> i) & 1u) image |= 1u << w[i];
            for (int x = 0; x <= r; ++x) for (int z = 0; z <= r; ++z) {
                ++assignments;
                int m = std::popcount(a0[x].mask & a1[y].mask)
                      + std::popcount(a0[x].mask & a2[z].mask)
                      + std::popcount(image & a2[z].mask);
                int margin = a0[x].value + a1[y].value + a2[z].value - 2*table.rate[d].u*m;
                check(margin >= 0,"unfunded triple");
                minimum = std::min(minimum,margin);
            }
        }
    }

public:
    CheckLine(const Charges& data, int degree) : table(data), d(degree), r(6-d), n(2*r) {
        for (int i = 0; i < n; ++i) {
            first[i] = i^1;
            id[i] = i;
        }
        Perm p = id;
        do {
            walks.push_back(p);
            bool mate = true, permutes = true;
            for (int i = 0; i < n; ++i) {
                if (p[i] == i || p[p[i]] != i) mate = false;
                if (p[i^1] != (p[i]^1)) permutes = false;
            }
            if (mate) mates.push_back(p);
            if (permutes) group.push_back(p);
        } while (std::next_permutation(p.begin(),p.begin()+n));
    }

    void run() {
        std::set<std::pair<Perm,Perm>> seen;
        for (const Perm& b : mates) for (const Perm& c : mates) {
            if (seen.contains({b,c})) continue;
            for (const Perm& g : group) {
                Perm u{},v{};
                for (int i = 0; i < n; ++i) {
                    u[g[i]] = g[b[i]];
                    v[g[i]] = g[c[i]];
                }
                seen.emplace(u,v);
            }
            for (const Perm& w : walks) compare(b,c,w);
        }
        check(seen.size() == mates.size()*mates.size() && accepted && used.size() == table.fee[d].size(), "incomplete orbits");
        std::cout << d << ' ' << seen.size() << ' ' << trials << ' ' << accepted << ' '
                  << assignments << ' ' << used.size() << ' ' << minimum << '\n';
    }
};
} // namespace

int main() try {
    Charges data;
    for (int d : {4,3,2}) CheckLine(data,d).run();
} catch (const std::exception& e) {
    std::cerr << "ERROR " << e.what() << '\n';
    return 2;
}
