// Integer verification of split.md. Build with a C++20 compiler.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Histogram = std::map<int, int>;
using Triple = std::array<int, 3>;
constexpr int inf = 100000;
constexpr int bonus[] = {0, 18, 24};
constexpr int pop(unsigned x) { return std::popcount(x); }

void show(const std::string& name, const Histogram& h) {
    if (h.empty() || h.begin()->first < 0) throw std::logic_error(name);
    int count = 0;
    long long sum = 0;
    for (auto [gap, n] : h) {
        count += n;
        sum += static_cast<long long>(gap) * n;
    }
    std::cout << name << ' ' << count << ' ' << h.begin()->first << ' '
              << h.begin()->second << ' ' << sum << '\n';
    for (auto [gap, n] : h) std::cout << "  " << gap << ' ' << n << '\n';
}

// Ordinary labels 0,1,2. Label 3 is T and label 4 is N.
constexpr int weight[] = {0, 1, 2, 0, 0};
struct Part {
    int z = 0, a = 0, t = 0, n = 0;
    void add(int label) {
        z += label == 0;
        a += label == 1;
        t += label == 3;
        n += label == 4;
    }
    int price(int d, bool marked) const {
        if (d == 6) return 0;
        if (d == 4) {
            if (t) return 12 * (2 - 2 * z - a);
            return 6 * (int(z == 1) + int(z + a == 1));
        }
        if (d == 3) {
            if (n) return 4;
            if (t) {
                if (z == 2) return 0;
                if (a == 2) return 14;
                if (z + a == 1) return 24;
                return 12;
            }
            if (a == 3) return -1;
            if (a == 2 && z == 1) return -4;
            return a == 1 && z == 0 ? 3 : 0;
        }
        if (marked) return 6 * (int(z == 1) + int(z + a == 1));
        if (t) {
            if (z) return 0;
            if (a) return 8;
            return 12 + 4 * (d == 1);
        }
        if (z == 1) return a ? -4 : -6 - 8 * (d == 1);
        return -2 * (z == 0 && a == 1 && d == 1);
    }
    Triple positions() const {
        if (n) return {4, 2, 2};
        Triple result = {2, 2, 2};
        for (int i = 0; i < z; ++i) result[i] = 0;
        for (int i = z; i < z + a; ++i) result[i] = 1;
        if (t) result[z + a] = 3;
        return result;
    }
};

struct Option {
    Triple dst = {-1, -1, -1};
    int f = 0, value = 0;
};

std::vector<Option> high_pair(Part p, Part q, int k) {
    // Choose a partial bijection for the doubled entries. The remaining
    // simple 2-regular bipartite graph has size 0, 2 or 3 on each side.
    Triple a = p.positions(), b = q.positions();
    std::vector<Option> result;
    for (int code = 0; code < (k == 3 ? 64 : 9); ++code) {
        Option o;
        int number = code;
        unsigned used = 0;
        bool ok = true;
        std::vector<int> left, right;
        for (int i = 0; i < k; ++i) {
            int j = number % (k + 1) - 1;
            number /= k + 1;
            if (j < 0) {
                if (a[i] == 3) ok = false;
                left.push_back(weight[a[i]]);
                continue;
            }
            if (used & (1u << j)) ok = false;
            used |= 1u << j;
            o.dst[i] = j;
            o.value += 6 * (weight[a[i]] + weight[b[j]]);
            if (a[i] == 3 && b[j] == 3) ++o.f;
            if (a[i] + b[j] == 7) o.value += 4;
        }
        if (!ok || left.size() == 1) continue;
        for (int j = 0; j < k; ++j) if (!(used & (1u << j))) {
            if (b[j] == 3) ok = false;
            right.push_back(weight[b[j]]);
        }
        if (!ok) continue;
        for (int x : left) for (int y : right) o.value += 3 * std::abs(x - y);
        if (left.size() == 3) {
            // Delete a perfect matching of maximum weight.
            int saved = 0;
            std::sort(right.begin(), right.end());
            do {
                int gain = 0;
                for (int i = 0; i < 3; ++i) gain += 3 * std::abs(left[i] - right[i]);
                saved = std::max(gain, saved);
            } while (std::next_permutation(right.begin(), right.end()));
            o.value -= saved;
        }
        result.push_back(o);
    }
    return result;
}

int distance(Part p, Part q, bool marked) {
    int v = 0;
    for (int h : {0, 1}) {
        int i = p.z + h * p.a, j = q.z + h * q.a;
        v += 6 * std::max(std::abs(i - j), int(marked && i == 1 && j == 1));
    }
    return v;
}

std::vector<Option> low_pair(Part p, Part q, int k, bool marked) {
    if (marked) return {Option{{-1, -1, -1}, 0, distance(p, q, true)}};
    std::vector<Option> result;
    if (p.t && q.t)
        result.push_back(Option{{-1, -1, -1}, 1, distance(p, q, false)});
    auto remove = [k](Part& s, int label) {
        if (label == -1) return true;
        if (label == 0) return s.z-- > 0;
        if (label == 1) return s.a-- > 0;
        return s.z + s.a + s.t < k;
    };
    int least = inf;
    for (int i = -1; i <= 2; ++i) for (int j = -1; j <= 2; ++j) {
        if ((i >= 0) != bool(q.t) || (j >= 0) != bool(p.t)) continue;
        Part u = p, v = q;
        if (!remove(u, i) || !remove(v, j)) continue;
        int ends = 6 * (std::max(i, 0) + std::max(j, 0));
        least = std::min(least, ends + distance(u, v, false));
    }
    if (least < inf) result.push_back(Option{{-1, -1, -1}, 0, least});
    return result;
}

Histogram lines(int d, bool marked) {
    int k = 6 - d;
    std::vector<Part> types;
    for (int t = 0; t <= int(!marked); ++t)
    for (int a = 0; a + t <= k; ++a)
    for (int z = 0; z + a + t <= k; ++z)
        types.push_back({z, a, t, 0});
    if (d == 3) types.push_back({0, 0, 0, 1});
    int n = static_cast<int>(types.size());
    std::vector<std::vector<Option>> pair(n * n);
    for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j)
        pair[i * n + j] = d >= 3 ? high_pair(types[i], types[j], k)
                                 : low_pair(types[i], types[j], k, marked);
    Histogram h;
    for (int i = 0; i < n; ++i) for (int j = i; j < n; ++j) for (int l = j; l < n; ++l) {
        int best = inf;
        for (auto& a : pair[i * n + j])
        for (auto& b : pair[j * n + l])
        for (auto& c : pair[l * n + i]) {
            int f = a.f + b.f + c.f;
            if (f == 3) continue;
            bool triangle = false;
            for (int x = 0; x < 3; ++x) {
                int y = a.dst[x];
                if (y >= 0 && b.dst[y] >= 0 && c.dst[b.dst[y]] == x) triangle = true;
            }
            if (!triangle) best = std::min(best, a.value + b.value + c.value + bonus[f]);
        }
        if (best == inf) throw std::logic_error("no options");
        int target = 0;
        for (int r : {i, j, l}) target += types[r].price(d, marked);
        ++h[best - target];
    }
    return h;
}

void points() {
    std::array<unsigned, 7> incidence{};
    std::array<std::array<unsigned, 7>, 7> edge{};
    int index = 0;
    for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) {
        unsigned bit = 1u << index++;
        incidence[i] |= bit;
        incidence[j] |= bit;
        edge[i][j] = edge[j][i] = bit;
    }
    std::vector<unsigned> forbidden;
    for (unsigned s = 0; s < 128; ++s) if (pop(s) == 4) {
        unsigned f = 0;
        for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j)
            if ((s & (1u << i)) && (s & (1u << j))) f |= edge[i][j];
        forbidden.push_back(f);
    }
    std::array<Histogram, 8> hist;
    int ordered = 0;
    for (unsigned mask = 0; mask < (1u << 21); ++mask) {
        int e = pop(mask), twice_m = e * (e - 1);
        int low = 0, threes = 0, red = 0;
        std::array<int, 7> d{};
        bool skip = false;
        for (int i = 0; i < 7; ++i) {
            d[i] = pop(mask & incidence[i]);
            if (d[i] == 5) skip = true;
            red += d[i] == 6;
            threes += d[i] == 3;
            low += d[i] < 3;
            twice_m -= d[i] * (d[i] - 1);
        }
        if (!low || red > 1 || skip) continue;
        for (unsigned f : forbidden) if ((mask & f) == f) {
            skip = true;
            break;
        }
        if (skip) continue;
        bool rare = threes == 6 && std::find(d.begin(), d.end(), 0) != d.end();
        for (int t = -1; t < 7; ++t) {
            if (t >= 0 && (red || d[t] > 2 || low == 1)) continue;
            int b = low - (t >= 0), gap = 12 * twice_m + 130 * (b - 1) - 8;
            gap -= 14 * (t >= 0) + 16 * rare;
            for (int i = 0; i < 7; ++i) {
                Part p;
                for (int j = 0; j < 7; ++j) if (j != i && !(mask & edge[i][j]))
                    p.add(j == t ? 3 : (rare && !d[j] ? 4 : std::min(d[j], 2)));
                gap += p.price(d[i], i == t);
                if (i != t) gap -= 12 * std::min(d[i], 2) * (6 - d[i]);
            }
            ++hist[b][gap];
            ordered += std::is_sorted(d.begin(), d.end());
        }
    }
    std::cout << "degree-ordered " << ordered << '\n';
    for (int i = 1; i <= 7; ++i) show("B" + std::to_string(i), hist[i]);
}

int main() {
    for (int d : {3, 4, 0, 1, 2}) show("J" + std::to_string(d), lines(d, false));
    for (int d = 0; d <= 2; ++d) show("T" + std::to_string(d), lines(d, true));
    points();
}
