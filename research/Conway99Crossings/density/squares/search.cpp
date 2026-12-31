// C++20, no external libraries. Read one ordered list of line pairs per
// line. A surviving branch is reported as OPEN. Never count it as excluded.
#include "paths.hpp"

#include <iostream>
#include <memory>
#include <string_view>

namespace squares {
struct Options {
    bool project = false, audit = false, flips = true, profile = false, branch = false;
};

class Search {
    using Count = std::uint64_t;
    const Pattern pattern;
    const Options flags;
    const MatchingTable table;
    Forms forms;
    Board board[limit+1]{};
    Plan next[limit]{};
    std::vector<Plan> remaining[limit+1];
    Domain candidates[limit][4];
    Domains pool;
    Count joined[limit]{}, passed[limit]{}, viable[limit]{};
    Count reduced = 0, open = 0;
    std::string name;

    bool individual(int n) const {
        for (const Plan& plan : remaining[n]) {
            if (plan.count < 2) break;
            for (int x = 0; x < 4; ++x)
                if (!plan.choices(board[n],x,nullptr)) return false;
        }
        return true;
    }

    // A singleton for every unused corner is only a necessary condition.
    // This routine may return false only if every branch is inconsistent.
    static bool extend(const Paths& paths, const Domains& sets) {
        std::size_t k = sets.size();
        for (std::size_t j = 0; j < sets.size(); ++j) {
            if (sets[j].size() > 1 && (k == sets.size() || sets[j].size() < sets[k].size()))
                k = j;
        }
        if (k == sets.size()) return true;
        for (const auto& c : sets[k]) {
            auto next_sets = sets;
            next_sets[k] = {c};
            if (paths.reduce(next_sets) && extend(paths,next_sets)) return true;
        }
        return false;
    }

    bool possible(int n) {
        int i = 0;
        for (const Plan& plan : remaining[n]) for (int x = 0; x < 4; ++x) {
            auto& domain = pool.at(i++);
            if (!plan.choices(board[n],x,&domain)) return false;
            if (flags.project && !flags.branch) {
                std::erase_if(domain, [&](const Choice& c) {
                    return !forms.project(n,c.row,1,board[n]) || !forms.project(n,c.row,-1,board[n]);
                });
                if (domain.empty()) return false;
            }
        }
        if (std::size_t(i) != pool.size()) throw std::logic_error("incomplete domains");
        Paths paths(board[n],n);
        if (!paths.reduce(pool)) return false;
        if (flags.branch && flags.project) {
            for (auto& domain : pool) {
                std::erase_if(domain, [&](const Choice& c) {
                    return !forms.project(n,c.row,1,board[n]) || !forms.project(n,c.row,-1,board[n]);
                });
                if (domain.empty()) return false;
            }
            if (!paths.reduce(pool)) return false;
        }
        ++reduced;
        if (flags.branch) return extend(paths,pool);
        std::cerr << "TEST " << name;
        for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j)
            if (pattern.free_of[i] & bit(j)) {
                std::cerr << ' ';
                for (int x = 0; x < 4; ++x)
                    std::cerr << first(board[n].adj[4*i+x] & square(j)) % 4;
            }
        std::cerr << '\n';
        // Test just one corner, with all its choices, from this same state.
        // If any trial survives, return OPEN.
        std::size_t k = pool.size();
        for (std::size_t j = 0; j < pool.size(); ++j)
            if (pool[j].size() > 1 && (k == pool.size() || pool[j].size() < pool[k].size()))
                k = j;
        if (k == pool.size()) return true;
        for (const auto& c : pool[k]) {
            auto next_pool = pool;
            next_pool[k] = {c};
            if (paths.reduce(next_pool)) return true;
        }
        return false;
    }

    void visit(int t, const Flips& flips) {
        const auto& plan = next[t];
        const Board& old = board[t];
        auto& b = candidates[t];
        for (int x = 0; x < 4; ++x)
            if (!plan.choices(old,x,&b[x])) return;
        for (const auto& c0 : b[0]) for (const auto& c1 : b[1]) {
            if (!c0.compatible(c1)) continue;
            for (const auto& c2 : b[2]) {
                if ((c1.row & c2.row) || !c0.compatible(c2)) continue;
                Bits used = (c0.row | c1.row | c2.row) & corners;
                for (const auto& c3 : b[3]) {
                    if ((c3.row & used) || !c3.compatible(c1) || !c3.compatible(c2)) continue;
                    Choice c[]{c0,c1,c2,c3};
                    ++joined[t];
                    Flips group = flips;
                    if (!forms.append(t,plan,table,c,group,old)) continue;
                    ++passed[t];
                    int n = t+1;
                    old.append(board[n],t,c);
                    if (flags.audit) board[n].audit(n);
                    if (n >= 7 && !individual(n)) continue;
                    ++viable[t];
                    if (n < pattern.n) visit(n,group);
                    else if (possible(n)) ++open;
                }
            }
        }
    }

public:
    Search(const std::string& code, Options f) :
        pattern(code), flags(f), table(pattern), forms(pattern,f.audit), pool(4*(21-pattern.n)), name(code) {
        board[0].start();
        for (int t = 0; t <= pattern.n; ++t) {
            if (t < pattern.n) next[t] = Plan(pattern,t,pattern.edges[t]);
            remaining[t] = unused(pattern,t);
        }
    }

    bool run(const std::string& code) {
        Flips group;
        if (flags.flips) group.set();
        else group.set(0);
        visit(0,group);
        int last = pattern.n-1;
        if (flags.profile) for (int i = 0; i <= last; ++i)
            std::cerr << code << ' ' << i+1 << ' ' << joined[i] << ' ' << passed[i]
                      << ' ' << viable[i] << '\n';
        std::cout << code << ' ' << joined[last] << ' ' << passed[last] << ' '
                  << viable[last] << ' ' << reduced << ' ' << open << std::endl;
        if (open) std::cerr << "OPEN " << code << ' ' << open << '\n';
        return !open;
    }
};
} // namespace squares

int main(int argc, char** argv) try {
    squares::Options flags;
    for (int i = 1; i < argc; ++i) {
        std::string_view option(argv[i]);
        if (option == "--project") flags.project = true;
        else if (option == "--branch") flags.branch = true;
        else if (option == "--audit") flags.audit = true;
        else if (option == "--no-flips") flags.flips = false;
        else if (option == "--profile") flags.profile = true;
        else throw std::invalid_argument("unknown option");
    }
    std::string code;
    bool good = true, read = false;
    while (std::cin >> code) {
        auto task = std::make_unique<squares::Search>(code,flags);
        if (!task->run(code)) good = false;
        read = true;
    }
    if (!read || !std::cin.eof()) throw std::runtime_error("input error");
    return good ? 0 : 1;
} catch (const std::exception& e) {
    std::cerr << "ERROR " << e.what() << '\n';
    return 2;
}
