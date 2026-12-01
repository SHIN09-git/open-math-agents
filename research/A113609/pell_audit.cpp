// Independent check: generate prime pairs, construct an integer Pell solution,
// and certify its norm and divisibility with GMP. No approximate root test.
// Build: g++ -O3 -std=c++17 -fopenmp pell_audit.cpp -lgmp -o pell_audit
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <gmp.h>
#include <iostream>
#include <string>
#include <vector>

struct Workspace {
    mpz_t y, prev, value, x, remainder;
    Workspace() { mpz_inits(y, prev, value, x, remainder, nullptr); }
    ~Workspace() { mpz_clears(y, prev, value, x, remainder, nullptr); }
};

static unsigned long checked_denominator(int D, Workspace& w) {
    const int t = static_cast<int>(std::sqrt(D));
    if (t * t >= D || (t + 1) * (t + 1) <= D) std::abort();
    // The initial convergent t/1 has denominator one.
    mpz_set_ui(w.y, 1);
    mpz_set_ui(w.prev, 0);
    int shift = t, divisor = D - t * t;
    for (;;) {
        const int a = (t + shift) / divisor;
        if (a == 2 * t) break;
        mpz_addmul_ui(w.prev, w.y, a);
        mpz_swap(w.y, w.prev);
        shift = a * divisor - shift;
        divisor = (D - shift * shift) / divisor;
    }

    // A successful test exhibits (x,y) itself, independent of how y was found.
    mpz_mul(w.value, w.y, w.y);
    mpz_mul_ui(w.value, w.value, D);
    mpz_add_ui(w.value, w.value, 1);
    mpz_sqrtrem(w.x, w.remainder, w.value);
    if (mpz_sgn(w.y) <= 0 || mpz_sgn(w.remainder) != 0) std::abort();
    return mpz_fdiv_ui(w.y, 2UL * D);
}

int main(int argc, char** argv) {
    if (argc != 2) { std::cerr << "usage: pell_audit LAST\n"; return 2; }
    const int limit = std::stoi(argv[1]);
    if (limit < 15 || limit > 100000000) return 2;
    // The smallest eligible base is 3. Generate the primes themselves.
    const int bound = limit / 3;
    std::vector<bool> prime(bound + 1, true);
    prime[0] = prime[1] = false;
    for (int i = 2; i * i <= bound; ++i)
        if (prime[i]) for (int j = i * i; j <= bound; j += i) prime[j] = false;
    std::vector<int> primes;
    for (int i = 3; i <= bound; i += 2) if (prime[i]) primes.push_back(i);

    std::vector<int> products;
    for (std::size_t i = 0; i < primes.size() && primes[i] <= limit / primes[i]; ++i) {
        const int p = primes[i];
        for (std::size_t j = i + 1; j < primes.size() && primes[j] <= limit / p; ++j)
            if (p % 4 != primes[j] % 4) products.push_back(p * primes[j]);
    }
    std::uint64_t baseline = 0, missing = 0;
    std::vector<int> even, odd;
    #pragma omp parallel
    {
        Workspace w;
        #pragma omp for schedule(dynamic, 1024) reduction(+:missing,baseline)
        for (std::size_t i = 0; i < products.size(); ++i) {
            const int D = products[i];
            if (D <= 10000000) ++baseline;
            const auto residue = checked_denominator(D, w);
            if (residue % D != 0) ++missing;
            else {
                #pragma omp critical
                (residue == 0 ? even : odd).push_back(D);
            }
        }
    }
    auto print_list = [](std::vector<int>& v) {
        std::sort(v.begin(), v.end());
        std::cout << "[";
        for (std::size_t i = 0; i < v.size(); ++i) std::cout << (i ? "," : "") << v[i];
        std::cout << "]";
    };
    std::cout << "{\"last\":" << limit << ",\"tested\":" << products.size()
              << ",\"through_10000000\":" << baseline << ",\"not_divisible\":" << missing
              << ",\"even_cases\":";
    print_list(even);
    std::cout << ",\"odd_cases\":";
    print_list(odd);
    std::cout << "}\n";
}
