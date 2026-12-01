// Independent check of OEIS A067599 for 2 <= n < 10^12.
// Build and run: c++ -O2 -std=c++17 crosscheck.cpp -o crosscheck && ./crosscheck
//
// With largest prime q < 10^4, enumerate products and compute their encodings
// directly. With q >= 10^4, its exponent e is at most two and the prefix uses
// at most six digits. Parse every such prefix as prime/exponent pairs, then
// use the linear or quadratic formula to recover q. Check each integer root.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using u64 = std::uint64_t;
constexpr u64 limit = 999999999999ULL;
constexpr u64 cutoff = 10000;
u64 powers_of_ten[13] = {1};
std::vector<bool> prime(100000, true);
std::vector<u64> small_primes;
std::vector<u64> hits;
u64 small_values = 0, prefixes = 0;

int digits(u64 v) {
    int count = 1;
    while (v >= 10) { v /= 10; ++count; }
    return count;
}

void enumerate_small_prime_products(u64 product, u64 encoding, std::size_t begin) {
    for (std::size_t i = begin; i < small_primes.size(); ++i) {
        u64 p = small_primes[i], start = encoding * powers_of_ten[digits(p)] + p;
        if (start * 10 + 1 > limit || product * p > limit) break;
        u64 value = product * p;
        for (unsigned e = 1; value <= limit; ++e) {
            u64 code = start * powers_of_ten[digits(e)] + e;
            if (code > limit) break;
            ++small_values;
            if (code == value) hits.push_back(value);
            enumerate_small_prime_products(value, code, i + 1);
            value *= p;
        }
    }
}

bool exact_prime(u64 n) {
    if (n < prime.size()) return prime[n];
    if (n % 2 == 0) return false;
    for (u64 divisor = 3; divisor * divisor <= n; divisor += 2)
        if (n % divisor == 0) return false;
    return true;
}

void check_large_final_prime(u64 product, u64 code, u64 previous, int prefix_width) {
    ++prefixes;
    for (int d = 5; d + 1 + prefix_width <= 12; ++d) {
        for (u64 e = 1; e <= 2; ++e) {
            const u64 lower = powers_of_ten[d-1];
            if (product > limit / lower || (e == 2 && product > limit / lower / lower)) continue;
            const u64 b = code * powers_of_ten[d+1] + e;
            u64 q;
            if (e == 1) {
                if (product <= 10 || b % (product - 10)) continue;
                q = b / (product - 10);
            } else {
                const u64 disc = 100 + 4 * product * b;
                u64 root = std::sqrt(static_cast<long double>(disc));
                while ((root+1) * (root+1) <= disc) ++root;
                while (root * root > disc) --root;
                if (root * root != disc || (root + 10) % (2 * product)) continue;
                q = (root + 10) / (2 * product);
            }
            if (q < lower || q >= 10*lower || q <= previous) continue;
            const u64 encoded = b + 10*q;
            if (encoded <= limit && exact_prime(q)) hits.push_back(encoded);
        }
    }
}

void parse_prefix(const std::string &s, int pos, u64 product, u64 previous, u64 code) {
    // Each successful parse gives one cofactor and its final prime bound.
    if (pos == static_cast<int>(s.size())) {
        check_large_final_prime(product, code, previous, pos);
        return;
    }
    if (s[pos] == '0') return;
    u64 p = 0;
    for (int split = pos + 1; split < static_cast<int>(s.size()); ++split) {
        p = 10*p + (s[split-1]-'0');
        if (p <= previous || !prime[p] || s[split] == '0') continue;
        unsigned e = 0, multiplied = 0;
        u64 value = product;
        for (int after = split+1; after <= static_cast<int>(s.size()); ++after) {
            e = 10*e + (s[after-1]-'0');
            while (multiplied < e && value <= limit/cutoff/p) { value *= p; ++multiplied; }
            if (multiplied < e) break;
            parse_prefix(s, after, value, p, code);
        }
    }
}

int main() {
    for (int d=1; d<=12; ++d) powers_of_ten[d] = 10 * powers_of_ten[d-1];
    prime[0] = prime[1] = false;
    for (u64 p=2; p*p < prime.size(); ++p)
        if (prime[p]) for (u64 k=p*p; k<prime.size(); k+=p) prime[k]=false;
    for (u64 p=2; p<cutoff; ++p) if (prime[p]) small_primes.push_back(p);
    enumerate_small_prime_products(1, 0, 0);
    check_large_final_prime(1, 0, 1, 0);
    for (u64 code=1; code<1000000; ++code)
        parse_prefix(std::to_string(code), 0, 1, 1, code);
    std::sort(hits.begin(), hits.end());
    std::cout << "Small-prime factorizations tested: " << small_values
              << "\nLarge-prime prefix parses tested: " << prefixes
              << "\nFixed points below 10^12: " << hits.size() << '\n';
    for (auto n : hits) std::cout << n << '\n';
}
