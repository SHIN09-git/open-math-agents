// Exhaustive fixed-point search for OEIS A067599 for inputs of up to 18 digits.
// GCC or Clang with unsigned 128-bit integer support is required.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using Integer = std::uint64_t;
using Wide = __uint128_t;

std::array<Integer, 19> powers_of_ten{1};
std::vector<Integer> prefix_primes;
unsigned digit_limit;
Integer limit;
Integer prefixes_tested = 0;
Integer fixed_points = 0;

unsigned digits(Integer value) {
    return static_cast<unsigned>(
        std::upper_bound(powers_of_ten.begin() + 1, powers_of_ten.end(), value)
        - powers_of_ten.begin());
}

Integer power_at_most(Integer base, unsigned exponent, Integer bound) {
    Wide value = 1;
    for (unsigned i = 0; i < exponent; ++i) {
        value *= base;
        if (value > bound) return bound + 1;
    }
    return static_cast<Integer>(value);
}

bool is_prime(Integer value) {
    if (value < 2 || value % 2 == 0) return value == 2;
    for (Integer p = 3; p <= value / p; p += 2) {
        if (value % p == 0) return false;
    }
    return true;
}

// m is the product of the chosen prime powers, c is their decimal encoding.
// The final prime q has d digits and exponent e. The equation becomes
// m*q^e = scale*q + constant. For e >= 2, dividing by q gives a strictly
// increasing left side and a strictly decreasing right side for positive q.
void check_final_prime(Integer m, Integer c, unsigned prefix_width, Integer least) {
    const Integer cap = limit / m;
    for (unsigned d = digits(least); prefix_width + d + 1 <= digit_limit; ++d) {
        const Integer lo = std::max(least, powers_of_ten[d - 1]);
        const Integer hi = powers_of_ten[d] - 1;
        if (lo > cap) break;

        Integer lo_power = 1;
        for (unsigned e = 1; lo_power <= cap / lo; ++e) {
            lo_power *= lo;
            const unsigned exponent_width = digits(e);
            if (prefix_width + d + exponent_width > digit_limit) break;
            const Integer scale = powers_of_ten[exponent_width];
            const Integer constant = c * powers_of_ten[d + exponent_width] + e;
            Integer q;
            if (e == 1) {
                if (m <= scale || constant % (m - scale) != 0) continue;
                q = constant / (m - scale);
            } else {
                if (Wide(m) * lo_power > Wide(scale) * lo + constant) continue;
                if (Wide(m) * power_at_most(hi, e, cap) < Wide(scale) * hi + constant) continue;
                Integer left = lo;
                Integer right = hi;
                while (left < right) {
                    const Integer mid = left + (right - left) / 2;
                    if (Wide(m) * power_at_most(mid, e, cap) < Wide(scale) * mid + constant) {
                        left = mid + 1;
                    } else {
                        right = mid;
                    }
                }
                q = left;
            }

            if (q < lo || q > hi) continue;
            const Integer value = power_at_most(q, e, cap);
            if (value <= cap && Wide(m) * value == Wide(scale) * q + constant && is_prime(q)) {
                ++fixed_points;
                std::cout << "Fixed point: " << m * value << '\n';
            }
        }
    }
}

void visit(Integer m, Integer c, unsigned prefix_width, std::size_t first, Integer least) {
    ++prefixes_tested;
    check_final_prime(m, c, prefix_width, least);

    // If every remaining prime has exponent 1 and there are at least two,
    // the encoded extension exceeds 100*(c+1) times the product of those primes.
    // Otherwise one prime is repeated, and the extension multiplies m by at least p^3.
    const bool needs_repetition = Wide(m) <= 100 * (Wide(c) + 1);
    for (std::size_t i = first; i < prefix_primes.size(); ++i) {
        const Integer p = prefix_primes[i];
        const unsigned prime_width = digits(p);
        if (prefix_width + 2 * (prime_width + 1) > digit_limit) break;
        if (Wide(p) * p * (needs_repetition ? p : 1) > limit / m) break;

        const Integer with_prime = c * powers_of_ten[prime_width] + p;
        Integer value = m;
        for (unsigned e = 1; value <= limit / p / (p + 1); ++e) {
            value *= p;
            const unsigned exponent_width = digits(e);
            if (prefix_width + 2 * prime_width + exponent_width + 1 > digit_limit) break;
            visit(value, with_prime * powers_of_ten[exponent_width] + e,
                  prefix_width + prime_width + exponent_width, i + 1, p + 1);
        }
    }
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: bounded_search <digits from 4 to 18>\n";
        return 2;
    }
    const std::string_view arg = argv[1];
    const auto result = std::from_chars(arg.data(), arg.data() + arg.size(), digit_limit);
    if (result.ec != std::errc{} || result.ptr != arg.data() + arg.size()
        || digit_limit < 4 || digit_limit > 18) {
        std::cerr << "Expected a decimal digit count from 4 to 18.\n";
        return 2;
    }
    for (unsigned i = 1; i <= 18; ++i) powers_of_ten[i] = 10 * powers_of_ten[i - 1];
    limit = powers_of_ten[digit_limit] - 1;
    const Integer max_prime = powers_of_ten[digit_limit / 2 - 1] - 1;
    std::vector<bool> sieve(max_prime + 1, true);
    for (Integer p = 2; p <= max_prime; ++p) {
        if (!sieve[p]) continue;
        prefix_primes.push_back(p);
        if (p <= max_prime / p) {
            for (Integer k = p * p; k <= max_prime; k += p) sieve[k] = false;
        }
    }
    visit(1, 0, 0, 0, 2);
    std::cout << "Digits: " << digit_limit << ", prefixes: " << prefixes_tested
              << ", fixed points: " << fixed_points << '\n';
}
