// Integer charges for the line and point checks. All values in the data
// files, including the threshold at a nine-grid point, use a common scale.
#pragma once
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>

namespace budget {
inline void check(bool condition, const char* message) {
    if (!condition) throw std::logic_error(message);
}

struct Rate {
    int u, mu, marked, one, other;
};

struct Charges {
    int unit{}, target{};
    std::array<Rate,5> rate{};
    std::array<std::map<int,int>,5> fee;
    int top[5][9][3]{};

    Charges() {
        std::ifstream file("rates.txt");
        check(bool(file >> unit >> target), "missing rates");
        check(0 < unit && unit <= 100000 && -20*unit <= target && target < 0,
              "invalid scale or target");
        for (int i = 0; i <= 4; ++i) {
            int d;
            auto& r = rate[i];
            check(bool(file >> d >> r.u >> r.mu >> r.marked >> r.one >> r.other)
                  && d == i && r.u >= 0, "invalid rate");
            for (int a : {r.u,r.mu,r.marked,r.one,r.other})
                check(-4*unit <= a && a <= 4*unit, "rate out of range");
        }
        file >> std::ws;
        check(file.eof() && rate[0].u == 0 && rate[1].u % 3 == 0, "rates");
        std::ifstream flags("fees.txt");
        int d,s,w;
        while (flags >> d) {
            check(bool(flags >> s >> w) && 2 <= d && d <= 4 && s >= 0 && s < 900000 &&
                  -10*unit <= w && w <= 10*unit && fee[d].emplace(s,w).second, "bad fee");
            if (s % 1000 != 999) {
                int b = s / 100000, z = s / 100 % 10;
                check(z <= 2, "invalid mark");
                // Starting the bound at zero is safe even for negative fees.
                auto& m = top[d][b][z];
                m = std::max(m,w);
            }
        }
        check(flags.eof() && !fee[4].empty(), "missing fees");
    }

    // At a point with nine grids there is exactly one degree-zero label.
    int weight(int d, int j, int k, bool same, int adjacent) const {
        const auto& r = rate[d];
        if (same) return j == 0 ? std::max(-2*r.u,-r.mu) : std::max(0,r.mu);
        auto bias = [&](int a) { return a == 0 ? r.marked : a == 1 ? r.one : 0; };
        int x = std::min(2,j-adjacent), y = std::min(2,k-adjacent);
        int z = (j == 0)+(k == 0);
        return std::max({2*r.marked-r.u*z, 2*r.other,
                         2*r.one+unit*(std::min(1,x)+std::min(1,y)), unit*(x+y)})
               - bias(j) - bias(k);
    }
};
} // namespace budget
