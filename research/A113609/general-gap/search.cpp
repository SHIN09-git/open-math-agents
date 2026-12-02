#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <exception>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>
#include <omp.h>

// Search both signs of u^e +/- 2 = v^f, including composite and divisible bases.
using U64 = std::uint64_t;
constexpr U64 cutoff = 1'000'000;

static bool is_prime(unsigned n) {
    if (n < 2) return false;
    for (unsigned d = 2; d <= n / d; ++d)
        if (n % d == 0) return false;
    return true;
}

static unsigned pow_mod(unsigned x, unsigned e, unsigned m) {
    unsigned result = 1;
    while (e) {
        if (e & 1) result = result * x % m;
        x = x * x % m;
        e >>= 1;
    }
    return result;
}

static std::vector<bool> admissible(unsigned m, unsigned e, unsigned f, int sign) {
    std::vector<bool> powers(m), allowed(m);
    for (unsigned n = 0; n < m; ++n) powers[pow_mod(n, f, m)] = true;
    for (unsigned n = 0; n < m; ++n)
        allowed[n] = powers[(pow_mod(n, e, m) + m + 2 * sign) % m];
    return allowed;
}

static U64 root_bound(const mpz_class& high, unsigned e) {
    mpz_class result;
    mpz_root(result.get_mpz_t(), high.get_mpz_t(), e);
    if (!mpz_fits_ulong_p(result.get_mpz_t()))
        throw std::overflow_error("base does not fit in unsigned long");
    return result.get_ui();
}

struct Filter {
    unsigned modulus;
    std::vector<U64> masks;
};

static std::vector<Filter> block_filters(const std::vector<unsigned>& wheel, U64 step,
                                         unsigned e, unsigned f, int sign) {
    std::vector<Filter> filters;
    for (unsigned m = 5; m < 500; ++m) {
        if (!is_prime(m) || m % f != 1 || std::find(wheel.begin(), wheel.end(), m) != wheel.end())
            continue;
        const auto ok = admissible(m, e, f, sign);
        std::vector<U64> masks(m);
        for (unsigned start = 0; start < m; ++start) {
            unsigned residue = start;
            for (unsigned i = 0; i < 64; ++i) {
                if (ok[residue]) masks[start] |= U64(1) << i;
                residue = (residue + step % m) % m;
            }
        }
        filters.push_back({m, std::move(masks)});
    }
    return filters;
}

static unsigned long long scan_pair(const mpz_class& high, unsigned e, unsigned f, int sign) {
    const U64 bound = root_bound(high + 2, e);
    std::vector<unsigned> wheel{2};
    std::vector<U64> residues{1};
    U64 step = 2;
    const std::vector<unsigned> preferred = f == 3 ?
        std::vector<unsigned>{27, 7, 13, 19, 37, 43, 67} :
        std::vector<unsigned>{25, 11, 31, 41, 61, 71};
    for (unsigned m : preferred) {
        if (step > bound / m) break;
        const auto ok = admissible(m, e, f, sign);
        std::vector<U64> next;
        for (unsigned k = 0; k < m; ++k) {
            const U64 offset = step * k;
            for (U64 a : residues)
                if (ok[(offset + a) % m]) next.push_back(offset + a);
        }
        residues.swap(next);
        wheel.push_back(m);
        step *= m;
    }
    const auto filters = block_filters(wheel, step, e, f, sign);

    unsigned long long exact = 0, hits = 0;
    #pragma omp parallel for schedule(static) reduction(+:exact,hits)
    for (std::size_t j = 0; j < residues.size(); ++j) {
        mpz_class value, other, root;
        for (U64 start = residues[j]; start <= bound;) {
            const U64 count = std::min<U64>(64, 1 + (bound - start) / step);
            U64 bits = count == 64 ? ~U64(0) : (U64(1) << count) - 1;
            for (const auto& filter : filters) {
                bits &= filter.masks[start % filter.modulus];
                if (!bits) break;
            }
            while (bits) {
                const unsigned i = __builtin_ctzll(bits);
                bits &= bits - 1;
                const U64 base = start + step * i;
                if (base < 3) continue;
                ++exact;
                mpz_ui_pow_ui(value.get_mpz_t(), base, e);
                other = value + 2 * sign;
                const mpz_class& smaller = sign == 1 ? value : other;
                if (smaller < cutoff || smaller > high) continue;
                if (mpz_root(root.get_mpz_t(), other.get_mpz_t(), f)) {
                    ++hits;
                    #pragma omp critical
                    std::cout << "hit: " << base << "^" << e << " + (" << 2*sign
                              << ") = " << root << "^" << f << "\n";
                }
            }
            if ((bound - start) / step < 64) break;
            start += 64 * step;
        }
    }
    std::cout << "e=" << e << " f=" << f << " delta=" << 2*sign
              << " max_base=" << bound << " wheel=" << step << " classes=" << residues.size()
              << " exact=" << exact << " hits=" << hits << std::endl;
    return hits;
}

static unsigned long long scan_high_exponents(const mpz_class& high) {
    const mpz_class endpoint = high + 2;
    unsigned long long bases = 0, tests = 0, hits = 0;
    for (unsigned e = 11; e < mpz_sizeinbase(endpoint.get_mpz_t(), 2); e += 2) {
        if (!is_prime(e)) continue;
        const U64 bound = root_bound(endpoint, e);
        if (bound < 3) break;
        #pragma omp parallel for schedule(static) reduction(+:bases,tests,hits)
        for (U64 base = 3; base <= bound; base += 2) {
            mpz_class value, other;
            mpz_ui_pow_ui(value.get_mpz_t(), base, e);
            ++bases;
            for (int delta : {-2, 2}) {
                other = value + delta;
                const mpz_class& smaller = delta == 2 ? value : other;
                if (smaller < cutoff || smaller > high) continue;
                ++tests;
                if (mpz_perfect_power_p(other.get_mpz_t())) {
                    ++hits;
                    #pragma omp critical
                    std::cout << "perfect-power neighbour: " << base << "^" << e
                              << " + (" << delta << ") = " << other << "\n";
                }
            }
        }
    }
    std::cout << "prime exponents >=11: odd_bases=" << bases << " exact=" << tests
              << " hits=" << hits << std::endl;
    return hits;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int digits = std::stoi(argv[1]);
    if (digits < 6 || digits > 90) return 2; // 64-bit wheel indices on LP64
    static_assert(sizeof(unsigned long) >= 8);
    mpz_class high;
    mpz_ui_pow_ui(high.get_mpz_t(), 10, digits);
    std::cout << "smaller member in [10^6, 10^" << digits << "]" << std::endl;
    unsigned long long hits = 0;
    for (int sign : {-1, 1}) {
        hits += scan_pair(high, 5, 3, sign);
        hits += scan_pair(high, 7, 3, sign);
        hits += scan_pair(high, 7, 5, sign);
    }
    hits += scan_high_exponents(high);
    std::cout << "total hits=" << hits << std::endl;
    return hits ? 1 : 0;
}
