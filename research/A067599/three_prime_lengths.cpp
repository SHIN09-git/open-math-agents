// Search the two cases with a single repeated prime before the final prime.
// Output p, a, q, b, d for each integral last-prime candidate.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;

static u64 place(u64 x) {
    u64 v = 10;
    while (v <= x) v *= 10;
    return v;
}

struct LengthSearch {
    int limit, step, size;
    std::vector<u64> table, baby;
    u64 heads = 0, candidates = 0;

    explicit LengthSearch(int digits) : limit(digits), step(1), size(1) {
        while (step * step < limit) ++step;
        while (size < 2 * step) size *= 2;
        table.resize(size);
        baby.resize(step);
    }

    int slot(u64 x) const {
        return static_cast<int>((x * 11400714819323198485ull >> 32) & (size - 1));
    }

    void test(u64 p, unsigned a, u64 q, unsigned b, u64 m, u64 enc) {
        if (m <= 10) return;
        const u64 den = m - 10;
        if (10 * enc >= den || den > 100 * enc + 1 || std::gcd(10 * enc, den) != 1)
            return;
        ++heads;
        std::fill(table.begin(), table.end(), 0);
        u64 power = 1;
        for (int j = 0; j < step; ++j) {
            const u64 y = den - power;
            baby[j] = y;
            int h = slot(y);
            while (table[h] && table[h] != y) h = (h + 1) & (size - 1);
            table[h] = y;
            power = 10 * power % den;
        }
        u64 x = 10 * enc;
        for (int i = step; i < limit + step; i += step) {
            x = static_cast<u64>(static_cast<u128>(x) * power % den);
            int h = slot(x);
            while (table[h] && table[h] != x) h = (h + 1) & (size - 1);
            if (!table[h]) continue;
            for (int j = 0; j < step; ++j) {
                const int d = i - j;
                if (baby[j] == x && d <= limit) {
                    ++candidates;
                    std::cout << p << ' ' << a << ' ' << q << ' ' << b << ' ' << d << '\n';
                }
            }
        }
    }
};

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const int middle_limit = std::atoi(argv[1]), digits = std::atoi(argv[2]);
    if (middle_limit < 7 || middle_limit > 222222 || digits < 1 || digits > 65536) return 2;
    std::vector<bool> sieve(middle_limit + 1, true);
    for (int p = 2; p * p <= middle_limit; ++p)
        if (sieve[p])
            for (int q = p * p; q <= middle_limit; q += p) sieve[q] = false;
    std::vector<u64> primes;
    for (int p = 3; p <= middle_limit; ++p)
        if (sieve[p] && p != 5) primes.push_back(p);
    LengthSearch run(digits);
    for (u64 q : primes) {
        const u64 Q = place(q), h = q * q, e = 10 * Q + 10 * q + 2;
        if (h <= 1000 * Q) continue;
        const u64 low = (10 * e + 10) / (h - 1000 * Q) + 1;
        const u64 high = h <= 10000 * Q ? q - 1 :
            std::min(q - 1, (100 * e + 11) / (h - 10000 * Q));
        for (auto it = std::lower_bound(primes.begin(), primes.end(), low);
             it != primes.end() && *it <= high; ++it) {
            const u64 p = *it;
            run.test(p, 1, q, 2, p * h, 100 * Q * p + e);
        }
    }
    std::cerr << "a=1,b=2 heads " << run.heads << ", candidate lengths " << run.candidates << '\n';
    for (u64 p : primes) {
        u64 prev = 1;
        for (unsigned a = 2; a <= 22; ++a) {
            prev *= p;
            if (prev > 111111 * a) break;
            const u64 h = prev * p, A = p * place(a) + a;
            if (h <= 100 * (A + 1) || h > 10000 * A + 1111) continue;
            for (u64 Q = 10; Q / 10 <= static_cast<u64>(middle_limit); Q *= 10) {
                const u64 low = std::max({p + 1, Q/10, (100 * A * Q + 20)/(h - 100) + 1});
                u64 high = std::min(Q - 1, static_cast<u64>(middle_limit));
                if (h > 1000) high = std::min(high, (1000 * A * Q + 111)/(h - 1000));
                for (auto it = std::lower_bound(primes.begin(), primes.end(), low);
                     it != primes.end() && *it <= high; ++it) {
                    const u64 q = *it;
                    run.test(p, a, q, 1, h * q, 10 * A * Q + 10 * q + 1);
                }
            }
        }
    }
    std::cerr << "combined heads " << run.heads << ", candidate lengths " << run.candidates << '\n';
}
