// Independent local test for deficits.md. Included by audit.cpp after check().
#pragma once

namespace deficits {
using Shape = array<pair<int, int>, 7>;
using List = vector<int>;
map<Shape, int> surplus;
array<int, 4> counts{};

int basic(int d, int a) {
    int h = 12 - 2 * d - a;
    if (1 <= h && h <= 3)
        return h == 2 ? 2 : 3;
    return h % 2;
}

struct Test {
    using Refinement = int (*)(const Test &);
    Refinement refine = nullptr;
    Shape shape;
    int best = 1000;
    int t[7][7]{}, index[7][7]{};
    List ng[7];
    vector<pair<int, int>> pairs;

    int price(int i) const {
        const auto [d, a] = shape[i];
        int broken[3]{}, loss = 0, mixed = 0, linked = 0, active = 0;
        bool full_double = false;
        int double_loss = 0;
        for (int j : ng[i]) {
            int x = t[i][j], y = t[j][i];
            broken[y]++;
            loss += x + y - 2;
            if (x == 2) {
                full_double |= y == 0;
                double_loss += y;
            } else if (x == 1) {
                mixed++;
                linked += 2 - y;
            } else {
                active++;
            }
        }
        // A matching cannot break exactly one pair.
        if (broken[2] == 1 && broken[1] <= 1)
            return -1;
        if (broken[2] == 0 && broken[1] == 1)
            return -1;
        int fee = max(loss, basic(d, a));
        if (a % 2 && mixed < 3)
            fee = max(fee, 3);
        if (a % 2 == 0 && mixed && !active)
            fee = max(fee, 2);
        if (a == 4 && full_double) {
            if (!mixed)
                fee = max(fee, 4 * double_loss);
            else
                fee = max(fee, d == 2 || linked < 2 ? 4 : 2);
        }
        return fee + ((fee + a) & 1);
    }

    bool vectors() const {
        const int m = int(pairs.size());
        int rel[21][21]{}; // 1 for equality, -1 for opposite, 0 for unknown
        bool orth[21][21]{}, directed[21]{};
        int ends[21]{};
        vector<List> groups;
        for (int e = 0; e < m; ++e) {
            auto [i, j] = pairs[e];
            rel[e][e] = 1;
            ends[e] = (1 << i) | (1 << j);
            directed[e] = t[i][j] == 0 || t[j][i] == 0;
        }
        for (int i = 0; i < 7; ++i) {
            List all, in, out;
            for (int j : ng[i]) {
                int e = index[i][j];
                all.push_back(e);
                if (directed[e])
                    (t[i][j] == 0 ? in : out).push_back(e);
            }
            if (in.size() + out.size() == all.size()) {
                groups.push_back(in);
                groups.push_back(out);
                for (int e : in)
                    for (int f : out)
                        orth[e][f] = orth[f][e] = true;
            } else {
                groups.push_back(all);
            }
        }
        for (const auto &s : groups)
            if (s.size() == 2)
                rel[s[0]][s[1]] = rel[s[1]][s[0]] = -1;

        // Transitive closure of all signed two-term relations.
        for (int k = 0; k < m; ++k)
            for (int i = 0; i < m; ++i)
                for (int j = 0; j < m; ++j) {
                    int v = rel[i][k] * rel[k][j];
                    if (v && rel[i][j] && v != rel[i][j])
                        return false;
                    if (v)
                        rel[i][j] = v;
                }
        for (int i = 0; i < m; ++i) {
            if (!directed[i])
                continue;
            for (int j = 0; j < m; ++j) {
                if (!directed[j] || (ends[i] & ends[j]) || rel[i][j] != 1)
                    continue;
                for (int k = 0; k < m; ++k)
                    for (int l = k + 1; l < m; ++l)
                        if (directed[k] && directed[l] && rel[i][k] == -1 && rel[i][l] == -1 &&
                            (ends[k] | ends[l]) == (ends[i] | ends[j]))
                            return false;
            }
        }
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < m; ++j)
                if (orth[i][j])
                    for (int k = 0; k < m; ++k)
                        for (int l = 0; l < m; ++l)
                            if (rel[i][k] && rel[j][l])
                                orth[k][l] = true;
        for (const auto &s : groups) {
            if (s.size() > 5 || any_of(s.begin(), s.end(), [&](int i) { return !directed[i]; }))
                continue;
            for (int i : s)
                for (int j : s)
                    for (int k : s)
                        if (i < j && j < k && orth[i][j] && orth[i][k] && orth[j][k])
                            return false;
        }
        for (int e = 0; e < m; ++e) {
            auto [i, j] = pairs[e];
            if (t[i][j] != 1 && t[j][i] != 1)
                continue;
            // Cancel opposite summands of (21) on the remaining five labels.
            List left;
            for (int f = 0; f < m; ++f) {
                if (ends[e] & ends[f])
                    continue;
                auto it = find_if(left.begin(), left.end(), [&](int g) { return rel[g][f] == -1; });
                if (it == left.end())
                    left.push_back(f);
                else
                    left.erase(it);
            }
            if (left.size() < 2)
                return false;
        }
        auto separated = [&](int e, int f) {
            for (int k = 0; k < m; ++k) {
                if (k != f && rel[e][k] == -1 && (ends[k] & ends[f]))
                    return true;
                if (k != e && rel[f][k] == -1 && (ends[k] & ends[e]))
                    return true;
            }
            return false;
        };
        for (int i = 0; i < 7; ++i) {
            List split, mixed, active;
            for (int j : ng[i]) {
                int e = index[i][j];
                if (t[i][j] == 1)
                    split.push_back(e);
                if (t[i][j] == 1 && t[j][i] == 1)
                    mixed.push_back(e);
                if (!t[i][j])
                    active.push_back(e);
            }
            if (shape[i].second == 2 && split.size() == 2 && separated(split[0], split[1]))
                return false;
            if (ng[i].size() == 3 && mixed.size() == 2 && active.size() == 1)
                for (int e : mixed)
                    if (separated(e, active[0]))
                        return false;
        }
        return true;
    }

    // Fill one whole row before moving to the next, checking a pair as
    // soon as the second entry is known. The Python test fills both at once.
    void fill_row(int i, int k, int left) {
        if (i == 7) {
            counts[1]++;
            // A line price needs reverse deficits from all six other rows.
            int sum = 0;
            for (int row = 0; row < 7; ++row) {
                int fee = price(row);
                if (fee < 0)
                    return;
                sum += fee;
            }
            counts[2]++;
            if (vectors()) {
                counts[3]++;
                best = min(best, refine ? refine(*this) : sum);
            }
            return;
        }
        int more = int(ng[i].size()) - k;
        if (left < 0 || left > 2 * more)
            return;
        if (!more) {
            fill_row(i + 1, 0, i < 6 ? shape[i + 1].second : 0);
            return;
        }
        int j = ng[i].at(k);
        if (j < 0 || j >= 7)
            throw runtime_error("invalid nonneighbor");
        for (int x = 0; x <= min(2, left); ++x) {
            if (j < i) {
                int y = t[j][i];
                if (x + y < 2 || (x == 2 && y < 2 && shape[i].second < 4) ||
                    (y == 2 && x < 2 && shape[j].second < 4))
                    continue;
            }
            t[i][j] = x;
            fill_row(i, k + 1, left - x);
        }
    }

    void graph(unsigned code) {
        pairs.clear();
        for (auto &v : ng)
            v.clear();
        unsigned bit = 1;
        for (int i = 0; i < 7; ++i)
            for (int j = 0; j < i; ++j, bit <<= 1)
                if (code & bit) {
                    ng[i].push_back(j);
                    ng[j].push_back(i);
                    index[i][j] = index[j][i] = int(pairs.size());
                    pairs.emplace_back(i, j);
                }
        counts[0]++;
        fill_row(0, 0, shape[0].second);
    }
};

void verify(const string &file, Test::Refinement refine = nullptr, bool deduct_base = true) {
    ifstream in(file);
    check(bool(in), "shape table missing");
    unsigned masks[7]{}, bit = 1;
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < i; ++j, bit <<= 1) {
            masks[i] |= bit;
            masks[j] |= bit;
        }
    string line;
    while (getline(in, line)) {
        istringstream stream(line);
        Test test;
        test.refine = refine;
        int base = 0;
        string key;
        for (auto &[d, a] : test.shape) {
            check(bool(stream >> key) && key.size() == 2 && key.find_first_not_of("0123456789") == string::npos,
                  "bad shape");
            d = key[0] - '0';
            a = key[1] - '0';
            check(d <= 6 && d != 5 && a <= 12 - 2 * d && a != 1, "bad line label");
            base += basic(d, a);
        }
        check(is_sorted(test.shape.begin(), test.shape.end()) && !surplus.count(test.shape), "shape order");
        check(bool(stream >> key), "missing local bound");
        stream >> ws;
        check(stream.eof(), "trailing shape data");
        const int before = counts[0];
        for (unsigned code = 0; code < (1u << 21); ++code) {
            int i = 0;
            while (i < 7 && popcount(code & masks[i]) == 6 - test.shape[i].first)
                ++i;
            if (i == 7)
                test.graph(code);
        }
        check(counts[0] > before, "nongraphical shape");
        int gain = -1;
        if (key == "-") {
            check(test.best == 1000, "shape claimed impossible: " + line);
        } else {
            check(key.size() <= 3 && key.find_first_not_of("0123456789") == string::npos,
                  "invalid bound");
            int bound = stoi(key);
            check(test.best < 1000 && test.best == bound && bound >= base, "shape bound: " + line);
            gain = bound - (deduct_base ? base : 0);
        }
        surplus.emplace(test.shape, gain);
    }
    cout << surplus.size() << " shapes, " << counts[0] << " graphs, " << counts[1]
         << " tables, " << counts[2] << " after line tests, " << counts[3]
         << " after vector tests" << endl;
}
} // namespace deficits
