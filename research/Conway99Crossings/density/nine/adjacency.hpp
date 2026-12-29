// Enforce the corner eigenvector equations with one matrix per unordered
// group pair. Each removal also applies on the transpose side.
#pragma once
#include "sums.hpp"

namespace nine {
class Blocks {
    using Byte = std::uint8_t;
    using Bits = std::uint16_t;
    using Marginals = std::array<int, 21>;
    using Masks = std::array<Byte, 8>;
    using Rows = std::array<Bits, 8>;
    struct Family {
        Rows domain{};
        std::vector<Masks> matrices; // four rows followed by four columns
    };
    struct Catalog {
        std::vector<int> index;
        std::vector<Family> all;
        Catalog() : index(625 * 626), all(1) {
            for (unsigned z = 0; z < 65536; z++) {
                Masks m{};
                int r = 0, c = 0;
                for (int i = 0; i < 4; i++) {
                    m[i] = Byte((z >> (4 * i)) & 15u);
                    r = r * 5 + std::popcount(unsigned(m[i]));
                    for (int j = 0; j < 4; j++) m[j + 4] |= Byte(((m[i] >> j) & 1) << i);
                }
                for (int i = 4; i < 8; i++) c = c * 5 + std::popcount(unsigned(m[i]));
                auto add = [&](int key) {
                    int& id = index[key];
                    if (!id) {
                        id = int(all.size());
                        all.emplace_back();
                    }
                    auto& f = all[id];
                    for (int j = 0; j < 8; j++) f.domain[j] |= Bits(1u << m[j]);
                    f.matrices.push_back(m);
                    if (f.matrices.size() > 96) throw std::logic_error("matrix capacity");
                };
                add(r * 625 + c);
                if ((z & 0x8421u) == 0 && std::equal(m.begin(), m.begin() + 4, m.begin() + 4))
                    add(625 * 625 + r);
            }
        }
    };
    struct Link {
        int left, right;
        const Family* family;
        Rows domain;
        int n;
        Byte active[96];
    };
    struct Ref {
        int index, slot;
    };
    struct Window {
        Ref ref;
        Bits group[6]{};
        int shift;
    };
    Join& join;
    const Data& data;
    std::vector<Marginals> margins;
    std::vector<Link> links;
    int where[21][21]{};
    std::array<bool, 84> queued{};
    int todo[84]{}, pending = 0;
    std::array<int, 84> priority;
    Selection selected{};

    void schedule(int id) {
        if (!queued[id]) {
            todo[pending++] = id;
            queued[id] = true;
        }
    }
    // Recompute all row masks after deleting matrices. The same link
    // represents a block and its transpose. Each affected corner is revisited.
    template <class Predicate> bool keep(int index, Predicate ok, bool& change) {
        auto& l = links[index];
        Rows now{};
        int n = 0;
        for (int j = 0; j < l.n; j++) {
            int k = l.active[j];
            const auto& a = l.family->matrices[k];
            if (!ok(k, a)) continue;
            l.active[n++] = Byte(k);
            for (int i = 0; i < 8; i++) now[i] |= Bits(1u << a[i]);
        }
        if (!n) return false;
        if (n == l.n) return true;
        change = true;
        for (int k = 0; k < 8; k++)
            if (now[k] != l.domain[k]) schedule(4 * (k >= 4 ? l.right : l.left) + (k & 3));
        l.n = n;
        l.domain = now;
        return true;
    }
    Ref row(int vertex, int h) const {
        int e = vertex / 4;
        return {where[e][h], vertex % 4 + 4 * (e > h)};
    }
    unsigned domain(Ref r) const { return r.index < 0 ? 1u : links[r.index].domain[r.slot]; }
    bool restrict_mask(Ref r, unsigned choices, bool& change) {
        if (!(domain(r) & choices)) return false;
        if (!(domain(r) & ~choices)) return true;
        return keep(
            r.index, [&](int, const Masks& a) { return (choices >> a[r.slot]) & 1u; }, change);
    }
    bool equation(int id) {
        int e = id / 4, x = id % 4;
        const auto& c = data[selected[e]];
        Word target = 0u - 4u * c.sum[std::size_t(1) << x];
        Term terms[12];
        Window windows[12];
        int n = 0, bits = 0;
        for (int h = 0; h < 21; h++)
            if (c.demand[x][h]) {
                const auto& a = data[selected[h]];
                auto ref = row(id, h);
                unsigned choices = domain(ref);
                if (std::has_single_bit(choices)) {
                    target -= a.sum[std::countr_zero(choices)];
                    continue;
                }
                auto& t = terms[n];
                auto& w = windows[n];
                for (unsigned m = choices; m; m &= m - 1) {
                    int k = std::countr_zero(m);
                    t.put(a.sum[k], Count(1) << k);
                }
                if (t.n == 1) {
                    target -= t.value[0];
                    t.n = 0;
                    continue;
                }
                // Give each distinct contribution a private bit. Keep track
                // of all masks giving that contribution, not just one witness.
                w.shift = bits;
                w.ref = ref;
                if (bits + t.n > 48) throw std::logic_error("contribution count");
                for (int j = 0; j < t.n; j++) {
                    w.group[j] = Bits(t.label[j]);
                    t.label[j] = Count(1) << bits++;
                }
                ++n;
            }
        if (!n) return target == 0;
        Count full = (Count(1) << bits) - 1;
        Count hit = join.supported(target, terms, n, full);
        if (!hit) return false;
        if (hit == full) return true;
        bool changed = false;
        for (int j = 0; j < n; j++) {
            auto& w = windows[j];
            unsigned valid = 0;
            for (int k = 0; k < terms[j].n; k++)
                if (hit >> (w.shift + k) & 1u) valid |= w.group[k];
            if (!restrict_mask(w.ref, valid, changed)) return false;
        }
        return true;
    }
    bool propagate() {
        while (pending) {
            int id = todo[--pending];
            queued[id] = false;
            if (!equation(id)) {
                auto it = std::find(priority.begin(), priority.end(), id);
                std::iter_swap(it, priority.begin() + (it - priority.begin()) / 2);
                return false;
            }
        }
        return true;
    }

  public:
    Blocks(const Domains& opts, const Data& choices, Join& sums)
        : join(sums), data(choices), margins(data.size()) {
        std::iota(priority.begin(), priority.end(), 0);
        links.reserve(231);
        for (auto& ids : opts)
            for (int id : ids)
                for (int h = 0; h < 21; h++) {
                    int r = 0;
                    for (int x = 0; x < 4; x++) r = 5 * r + data[id].demand[x][h];
                    margins[id][h] = r;
                }
    }
    bool feasible(const Selection& take) {
        static const Catalog book;
        selected = take;
        links.clear();
        for (int e = 0; e < 21; e++)
            for (int h = e; h < 21; h++) {
                int r = margins[take[e]][h], c = margins[take[h]][e];
                if (!(r | c)) {
                    where[e][h] = where[h][e] = -1;
                    continue;
                }
                int i = book.index[e == h ? 625 * 625 + r : r * 625 + c];
                if (!i) return false;
                where[e][h] = where[h][e] = int(links.size());
                auto& l = links.emplace_back();
                l.left = e;
                l.right = h;
                l.family = &book.all[i];
                l.domain = l.family->domain;
                l.n = int(l.family->matrices.size());
                for (int j = 0; j < l.n; j++) l.active[j] = Byte(j);
            }
        queued.fill(true);
        pending = 84;
        std::reverse_copy(priority.begin(), priority.end(), todo);
        return propagate();
    }
    struct PairTest;
    bool common(int depth);
};
} // namespace nine
