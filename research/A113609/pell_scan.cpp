// Check odd, square-free semiprimes D == 3 (mod 4) on a closed interval.
// Build: g++ -O3 -std=c++17 -fopenmp pell_scan.cpp -o pell_scan
// Run: OMP_NUM_THREADS=4 ./pell_scan 1 10000000
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;

static U isqrt(U n) {
    U root = static_cast<U>(std::sqrt(static_cast<double>(n)));
    while ((root + 1) * (root + 1) <= n) ++root;
    while (root * root > n) --root;
    return root;
}

// For D == 3 (mod 4), -1 cannot be a Pell norm. The first period
// therefore ends at a norm +1 convergent. Compute its denominator mod 2D.
static U denominator(U D) {
    const U a0 = isqrt(D), modulus = 2 * D;
    U m = 0, d = 1, a = a0;
    U q_older = 1, q_old = 0;
    for (;;) {
        const U q = (a * q_old + q_older) % modulus;
        m = d * a - m;
        d = (D - m * m) / d;
        if (d == 1) {
            if (m != a0) std::abort();
            return q;
        }
        a = (a0 + m) / d;
        q_older = q_old;
        q_old = q;
    }
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: pell_scan FIRST LAST\n";
        return 2;
    }
    const int first = std::stoi(argv[1]), last = std::stoi(argv[2]);
    if (first < 1 || last < first || last > 100000000) return 2;

    // Only odd inputs are read. Zero means an odd prime (apart from 1).
    std::vector<std::uint16_t> smallest(last / 2 + 1, 0);
    for (int p = 3; p * p <= last; p += 2) {
        if (smallest[p / 2]) continue;
        for (int n = p * p; n <= last; n += 2 * p) {
            if (!smallest[n / 2]) smallest[n / 2] = p;
        }
    }
    U tested = 0, missing_factor = 0, even_multiple = 0;
    std::vector<int> survivors, even_cases;
    const int start = std::max(3, first + ((3 - first % 4 + 4) % 4));
    #pragma omp parallel for schedule(dynamic, 1024) reduction(+:tested,missing_factor,even_multiple)
    for (int D = start; D <= last; D += 4) {
        const int p = smallest[D / 2];
        if (!p) continue;
        const int q = D / p;
        if (p == q || smallest[q / 2]) continue;
        ++tested;
        const U residue = denominator(D);
        if (residue % D != 0) ++missing_factor;
        else if (residue == 0) {
            ++even_multiple;
            #pragma omp critical
            even_cases.push_back(D);
        }
        else {
            #pragma omp critical
            survivors.push_back(D);
        }
    }
    std::sort(even_cases.begin(), even_cases.end());
    std::sort(survivors.begin(), survivors.end());
    std::cout << "{\"first\":" << first << ",\"last\":" << last
              << ",\"tested\":" << tested << ",\"not_divisible\":" << missing_factor
              << ",\"even_multiple\":" << even_multiple << ",\"even_cases\":[";
    for (std::size_t i = 0; i < even_cases.size(); ++i)
        std::cout << (i ? "," : "") << even_cases[i];
    std::cout << "],\"survivors\":[";
    for (std::size_t i = 0; i < survivors.size(); ++i)
        std::cout << (i ? "," : "") << survivors[i];
    std::cout << "]}\n";
}
