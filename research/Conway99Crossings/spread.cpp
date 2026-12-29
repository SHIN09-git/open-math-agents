// Independent integer checks for spread.md.  Build with a C++20 compiler.
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Histogram = std::map<int, int>;

void show(const std::string& name, const Histogram& h, int floor) {
    if (h.empty() || h.begin()->first < floor) throw std::logic_error(name);
    int count = 0, sum = 0;
    for (auto [gap, n] : h) {
        count += n;
        sum += gap * n;
    }
    std::cout << name << ' ' << count << ' ' << h.begin()->first << ' '
              << h.begin()->second << ' ' << sum << '\n';
    for (auto [gap, n] : h) std::cout << "  " << gap << ' ' << n << '\n';
}

struct State {
    int w;
    bool marked;
    int price(int d) const {
        if (d == 6) return 0;
        if (!marked) return d == 4 ? 0 : -10 - (w == -8);
        return d == 3 ? 20 + w : 2 * (w + 7 * (w == -8));
    }
};

struct Layer {
    std::array<int, 3> dst;
    unsigned used, image;
};

std::vector<Layer> layers(int k) {
    std::vector<Layer> result;
    for (unsigned mask = 0; mask < (1u << (k * k)); ++mask) {
        int size = std::popcount(mask);
        if (size == k - 1 || size > k) continue;
        Layer a{{-1, -1, -1}, 0, 0};
        for (int i = 0; i < k * k; ++i) if (mask & (1u << i)) {
            a.used |= 1u << (i / k);
            a.image |= 1u << (i % k);
            a.dst[i / k] = i % k;
        }
        if (std::popcount(a.used) == size && std::popcount(a.image) == size)
            result.push_back(a);
    }
    return result;
}

Histogram branches(int d) {
    const int k = 6 - d;
    auto list = layers(k);
    // Reserve the last position and put any mandatory label first.
    const State labels[] = {{-6, true}, {0, true}, {-8, true}, {-8, false}, {0, false}};
    Histogram h;
    for (auto a : list) for (auto b : list) for (auto c : list) {
        bool triangle = false;
        for (int i = 0; i < k; ++i) {
            int j = a.dst[i];
            if (j >= 0 && b.dst[j] >= 0 && c.dst[b.dst[j]] == i) triangle = true;
        }
        if (triangle) continue;
        Layer maps[] = {a, b, c};
        for (auto x : labels) for (auto y : labels) for (auto z : labels) {
            State s[] = {x, y, z};
            int gap = 0;
            bool ok = true;
            for (int i = 0; i < 3; ++i) {
                auto left = maps[(i + 2) % 3], right = maps[i];
                bool t = s[i].marked;
                if (t && !(left.image & right.used & 1u)) {
                    ok = false;
                    break;
                }
                int r = k - 1;
                auto has = [r](unsigned bits) { return int((bits >> r) & 1u); };
                int special = has(left.image) + has(right.used);
                int degree = std::popcount(left.image) + std::popcount(right.used);
                gap += s[i].w * special + 16 * (degree - special - 2 * t) - s[i].price(d);
                State next = s[(i + 1) % 3];
                if (t && next.marked && right.dst[0] == 0) gap += 14;
                if (t && next.w == -8 && right.dst[0] == r) gap += 7;
                if (s[i].w == -8 && next.marked && right.dst[r] == 0) gap += 7;
            }
            if (ok) ++h[gap];
        }
    }
    return h;
}

Histogram points(int ell, int t) {
    Histogram h;
    bool present = t >= 0;
    int n = present ? 5 : 6;
    int w = ell ? 0 : (t == 0 ? -6 : -8);
    for (int six = 0; six <= int(!present && ell > 0); ++six)
    for (int four = 0; four <= n - six; ++four) {
        int three = n - four - six;
        int degree = ell + (present ? t : 0) + 3 * three + 4 * four + 6 * six;
        if (degree % 2) continue;
        int edges = degree / 2;
        int twice_m = edges * (edges - 1) - 6 * three - 12 * four - 30 * six;
        twice_m -= ell * (ell - 1) + (present ? t * (t - 1) : 0);
        int value = (ell == 0 ? -96 : ell == 1 ? 40 : 128)
                    + 96 * three + 64 * four - 16 * twice_m;
        if (present) value += 14 - 20 * int(ell == 0 || t == 0);
        value += 28 * (w == -8) + 16 * (w == -6);
        for (unsigned mask = 0; mask < (1u << n); ++mask) {
            int near = std::popcount(mask);
            if (!present ? near != 0 : (near > t || t - near > int(ell > 0))) continue;
            int gap = -value;
            for (int i = 0; i < n; ++i) {
                int d = i < six ? 6 : i < six + four ? 4 : 3;
                gap += State{w, present && !(mask & (1u << i))}.price(d);
            }
            ++h[gap];
        }
    }
    return h;
}

int main() {
    for (int d : {3, 4}) show("J" + std::to_string(d), branches(d), 0);
    for (int l = 0; l < 3; ++l) for (int t = -1; t <= 2; ++t)
        show("L" + std::to_string(l) + "T" + std::to_string(t), points(l, t), 2);
}
