// Second check of the twelve-corner obstruction. Included by audit.cpp.
// Build the nineteen vertices explicitly. The corner numbers depend on the
// unordered pair of labels and the two chosen endpoints.
#pragma once
namespace resolution {
using Mask = uint64_t;
struct Case {
    U adj[19]{};
    int quota[12][12]{}, key[12][12]{};
    Mask ones = 0, twos = 0;
    struct Partition {
        Mask pairs;
        int good;
    };
    vector<Partition> parts;
    array<vector<int>, 64> covering;
    vector<int> pivots;
    array<int, 7> hist{};

    void edge(int i, int j) {
        check(i != j && !(adj[i] & (1u << j)), "support edges");
        adj[i] |= 1u << j;
        adj[j] |= 1u << i;
    }
    void build(int k) {
        int corner[6][6]{}, n = 6;
        auto inactive = [k](int i, int j) {
            int first = i == 0 ? 1 : 0;
            return 2 * i + int(i < k && j != first);
        };
        for (int i = 0; i < 3; i++) {
            edge(2 * i, 2 * i + 1);
            edge(18, 2 * i);
            edge(18, 2 * i + 1);
            for (int j = i + 1; j < 3; j++) {
                for (int s : {2 * i, 2 * i + 1})
                    for (int t : {2 * j, 2 * j + 1}) {
                        edge(n, s);
                        edge(n, t);
                        corner[s][t] = corner[t][s] = n++;
                    }
                int s = inactive(i, j) ^ 1, t = inactive(j, i) ^ 1;
                edge(corner[s][2 * j], corner[s][2 * j + 1]);
                edge(corner[t][2 * i], corner[t][2 * i + 1]);
            }
        }
        for (int i = 0; i < 3; i++) {
            int j = (i + 1) % 3, l = (i + 2) % 3;
            for (int s : {2 * i, 2 * i + 1})
                edge(corner[s][inactive(j, i)], corner[s ^ 1][inactive(l, i)]);
        }
        int id = 0;
        for (int i = 0; i < 12; i++) {
            int total = 0;
            for (int j = 0; j < 12; j++)
                if (i != j) {
                    int r =
                        2 - int((adj[i + 6] >> (j + 6)) & 1) - popcount(adj[i + 6] & adj[j + 6]);
                    check(r >= 0 && r <= 2, "pair quota");
                    total += r;
                    quota[i][j] = r;
                    if (j > i && r) {
                        check(id < 64, "pair mask");
                        key[i][j] = key[j][i] = id;
                        (r == 1 ? ones : twos) |= Mask(1) << id++;
                    }
                }
            check(total == 12, "total corner quota");
        }
    }
    // Enumerate the unordered partition by always putting the least unused
    // point first. Every triple represents the neighbors of an exterior vertex.
    U triple[4]{};
    bool square() const {
        // Select the cell opposite the first cell. The two remaining cells
        // are also opposite. Add the two side neighbors of each cell.
        for (int opp = 1; opp <= 3; opp++) {
            bool ok = true;
            for (int i = 0; i < 4 && ok; i++)
                for (int j = 0; j < 4; j++)
                    if (j != i && j != (i ^ opp)) {
                        for (U s = triple[j]; s; s &= s - 1)
                            if (popcount(adj[countr_zero(s)] & triple[i]) >= 2)
                                ok = false;
                    }
            if (ok)
                return true;
        }
        return false;
    }
    void generate(int depth, U rest, Mask pairs) {
        if (depth == 4) {
            check(popcount(pairs) == 12 && (pairs & ones), "partition coverage");
            int idx = int(parts.size());
            parts.push_back({pairs, int(square())});
            for (Mask m = pairs & ones; m; m &= m - 1)
                covering[countr_zero(m)].push_back(idx);
            return;
        }
        int i = countr_zero(rest);
        for (int j = i + 1; j < 12; j++)
            if ((rest >> j & 1) && quota[i][j])
                for (int l = j + 1; l < 12; l++)
                    if ((rest >> l & 1) && quota[i][l] && quota[j][l]) {
                        U v = (1u << i) | (1u << j) | (1u << l), s = v << 6;
                        bool ok = true;
                        for (int b = 0; b < 19; b++)
                            if (popcount(adj[b] & s) + int(s >> b & 1) > 2)
                                ok = false;
                        if (!ok)
                            continue;
                        triple[depth] = s;
                        Mask bits = (Mask(1) << key[i][j]) | (Mask(1) << key[i][l]) |
                                    (Mask(1) << key[j][l]);
                        generate(depth + 1, rest ^ v, pairs | bits);
                    }
    }
    // Branch only on pairs with ORIGINAL quota one. Each valid completion
    // contains exactly one class covering the next pivot.
    void search(Mask free, Mask second, int depth, int score) {
        if (depth == 6) {
            check(!free && !second, "residual demands");
            hist[score]++;
            return;
        }
        Mask pending = ones & free;
        if (!pending)
            return;
        for (int pivot : pivots)
            if (pending >> pivot & 1) {
                for (int idx : covering[pivot]) {
                    const auto &[p, g] = parts[idx];
                    if (p & ~free)
                        continue;
                    search(free & ~(p & ~second), second & ~p, depth + 1, score + g);
                }
                break;
            }
    }
    void run(int k) {
        build(k);
        generate(0, 4095, 0);
        for (Mask m = ones; m; m &= m - 1)
            pivots.push_back(countr_zero(m));
        sort(pivots.begin(), pivots.end(),
             [&](int i, int j) { return covering[i].size() < covering[j].size(); });
        search(ones | twos, twos, 0, 0);
        int good = count_if(parts.begin(), parts.end(), [](auto p) { return p.good; });
        cout << "k = " << k << ": " << parts.size() << " partitions, " << good
             << " admit a square, counts";
        for (int v : hist)
            cout << ' ' << v;
        cout << endl;
        check(!hist[5] && !hist[6], "five square classes");
    }
};
inline void verify() {
    for (int k = 0; k <= 3; k++)
        Case{}.run(k);
}
} // namespace resolution
