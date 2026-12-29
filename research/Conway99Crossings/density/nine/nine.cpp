// Exclude a ten-grid point on no red line. C++20, no external libraries.
// See ../nine.md. Numbering is the order of census(Test::ten) in ../layers.hpp.
#include "balance.hpp"
#include "bounds.hpp"
#include "common.hpp"
#include <charconv>
#include <string_view>

namespace nine {
struct Config {
    bool symmetry = true, cuts = true, dump = false, grams = false;
    int part = 0, parts = 1;
};
struct Counts {
    Count first = 0, reps = 0, live = 0, paths = 0, single = 0, blocks = 0, open = 0;
};

class Search final : public CornerRows {
    const Config cfg;
    const Projection projection;
    const Symmetries autos;
    Join sums;
    Counts tally;
    Count orbit = 1, assigned = 0;

    void examine(const Paths& paths, const nine::Domains& opts, const Data& data,
                 const Projections& support) {
        Selection choice{};
        Balance balance(opts, data, paths.order, pos, sums);
        Cuts cuts(paths, opts, data, support, cfg.cuts);
        IndividualTest individual(opts, data);
        Blocks blocks(opts, data, sums);
        auto visit = [&](auto&& self, int u, const Cuts::Budget& budget,
                         const Partial& prefix) -> void {
            if (u == 1) {
                if (prefix.closed != 127u) throw std::logic_error("open line");
                if (!individual.check(choice)) return;
                add_count(tally.single, orbit);
                if (!blocks.feasible(choice)) return;
                add_count(tally.blocks, orbit);
                for (int e = 0; e < 21; e++) current[e] = *data[choice[e]].rows;
                if (cfg.dump) record("B ", std::to_string(orbit));
                if (blocks.common(1)) {
                    add_count(tally.open, orbit);
                    record("OPEN ", std::to_string(orbit));
                }
                return;
            }
            for (int i = paths.nodes[u].head; i != -1; i = paths.edges[i].next) {
                auto& a = paths.edges[i];
                Cuts::Budget next;
                if (cuts.active() && !cuts.extend(a, budget, next)) continue;
                choice[a.group] = a.id;
                Partial lines = prefix;
                if (balance.append(a.group, choice, lines))
                    self(self, a.to, cuts.active() ? next : budget, lines);
            }
        };
        visit(visit, paths.root, Cuts::Budget{}, Partial{});
    }
    void tables() {
        Moment moment{};
        int k = 0;
        for (int a = 0; a < dim; a++)
            for (int b = a; b < dim; b++) moment[k++] = 7 * gram[a][b];
        Wide target = expand(moment);
        Data data;
        nine::Domains opts;
        for (int e = 0; e < 21; e++) {
            Row sum = pos[e] < 0 ? Row{} : gram[pos[e]];
            for (auto& pat : patterns[e].at(sum)) {
                opts[e].push_back(int(data.size()));
                data.emplace_back(pat);
            }
        }
        Intervals range;
        bool changed = true;
        while (changed) {
            changed = false;
            if (!range.reduce(opts, data, target, changed)) return;
        }
        // Assign compact identifiers only to choices still present.
        int used = 0;
        for (int e = 0; e < 21; e++)
            for (int& id : opts[e]) {
                if (id != used) data[used] = data[id];
                id = used++;
                data[id].prepare(e, pos, projection);
            }
        data.erase(data.begin() + used, data.end());
        Projections support;
        support.reserve(used);
        for (const auto& c : data) support.emplace_back(c);
        do {
            changed = false;
            if (!prune(opts, data, support, changed)) return;
            if (changed) {
                bool again = true;
                while (again) {
                    again = false;
                    if (!range.reduce(opts, data, target, again)) return;
                }
            }
        } while (changed);
        Paths paths(opts, data, projection, range, target);
        if (!paths.total()) return;
        add_count(tally.live, orbit);
        for (Count i = 0; i < orbit; i++) add_count(tally.paths, paths.total());
        examine(paths, opts, data, support);
    }
    void second() override {
        ++tally.first;
        orbit = cfg.symmetry ? autos.orbit(gram) : 1;
        if (!orbit) return;
        if (assigned++ % cfg.parts != Count(cfg.part)) return;
        ++tally.reps;
        auto before = tally;
        tables();
        if (cfg.grams) {
            std::cout << "G ";
            for (int e : f) std::cout << pairs[e][0] << pairs[e][1];
            std::cout << " ";
            for (int i = 0; i < dim; i++)
                for (int j = i; j < dim; j++) std::cout << char('a' + gram[i][j] + 8);
            std::cout << " " << orbit << " " << tally.paths - before.paths << " "
                      << tally.single - before.single << " " << tally.blocks - before.blocks << " "
                      << tally.open - before.open << '\n';
        }
    }

  public:
    Search(const Edges& edges, const Config& options)
        : CornerRows(edges), cfg(options), projection(edges), autos(edges) {}
    Counts run() {
        enumerate_first();
        return tally;
    }
};

int number(std::string_view input) {
    int n = 0;
    auto end = input.data() + input.size();
    auto [pos, ec] = std::from_chars(input.data(), end, n);
    if (ec != std::errc{} || pos != end || n < 0)
        throw std::invalid_argument("expected nonnegative integer");
    return n;
}

int run(int argc, char** argv) {
    Config cfg;
    std::set<int> indices;
    for (int j = 1; j < argc; j++) {
        std::string_view arg = argv[j];
        if (arg == "--no-symmetry")
            cfg.symmetry = false;
        else if (arg == "--no-cuts")
            cfg.cuts = false;
        else if (arg == "--blocks")
            cfg.dump = true;
        else if (arg == "--grams")
            cfg.grams = true;
        else if (arg.starts_with("--part=")) {
            auto n = arg.find('/');
            if (n == arg.npos || n <= 7) throw std::invalid_argument("use --part=i/n, 0 <= i < n");
            cfg.part = number(arg.substr(7, n - 7));
            cfg.parts = number(arg.substr(n + 1));
            if (cfg.part >= cfg.parts) throw std::invalid_argument("part out of range");
        } else {
            int i = number(arg);
            if (i >= 75 || !indices.insert(i).second)
                throw std::invalid_argument("case out of range or repeated");
        }
    }
    auto fs = census(Test::ten);
    if (fs.size() != 75) throw std::logic_error("census size");
    bool ok = true;
    std::cout << "Part " << cfg.part << "/" << cfg.parts << " symmetry " << cfg.symmetry << " cuts "
              << cfg.cuts << '\n';
    std::cout << "# index | F | first representatives live paths individual blocks open\n";
    for (int i = 0; i < 75; i++)
        if (indices.empty() || indices.contains(i)) {
            auto t = Search(fs[i], cfg).run();
            std::cout << "F " << i << " | " << name(fs[i]) << " | " << t.first << ' ' << t.reps << ' '
                      << t.live << ' ' << t.paths << ' ' << t.single << ' ' << t.blocks << ' '
                      << t.open << std::endl;
            if (t.open) ok = false;
        }
    return ok ? 0 : 1;
}
} // namespace nine

int main(int argc, char** argv) {
    try {
        return nine::run(argc, argv);
    } catch (const std::exception& ex) {
        std::cerr << "Check failed: " << ex.what() << '\n';
        return 2;
    }
}
