// g++ -O3 -std=c++17 -fopenmp scan.cpp -o scan
// scan half|full FIRST LAST; single half|full D is accepted as scan half|full D D
// Semiprime filtering is applied even on intervals of length one.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;

static U isqrt(U n) {
    U t = static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while ((t + 1) * (t + 1) <= n) ++t;
    while (t * t > n) --t;
    return t;
}

struct Result { U residue, period; };

static Result pell(U D, bool half) {
    const U t = isqrt(D), m = 2*D;
    const U safe = std::numeric_limits<U>::max()/m - 1;
    U shift = 0, divisor = 1, old = 0, older = 1;
    for (U i = 0; ; ++i) {
        const U a = (t + shift) / divisor, next_shift = a*divisor - shift;
        // At the middle of an even period, the remaining coefficients occur in
        // reverse order. If u,v are the previous denominators, the denominator
        // of the fundamental solution is a*u^2 + 2*u*v.
        if (half && shift == next_shift) {
            const U inner = (Wide(a)*old + 2*older) % m;
            return {static_cast<U>(Wide(old)*inner % m), 2*i};
        }
        const U next = a <= safe ? (a*old + older) % m
                                 : static_cast<U>((Wide(a)*old + older) % m);
        const U next_divisor = (D-next_shift*next_shift)/divisor;
        if (next_divisor == 1) {
            if (half || next_shift != t || i % 2 != 1)
                throw std::logic_error("unexpected period for D = 3 mod 4");
            return {next, i+1};
        }
        shift = next_shift;
        divisor = next_divisor;
        older = old;
        old = next;
    }
}

static std::vector<unsigned> small_primes(unsigned limit) {
    std::vector<bool> composite(limit+1, false);
    std::vector<unsigned> primes;
    for (unsigned p=3; p<=limit; p+=2) {
        if (composite[p]) continue;
        primes.push_back(p);
        if (p<=limit/p)
            for (unsigned n=p*p; n<=limit; n+=2*p) composite[n]=true;
    }
    return primes;
}

struct Entry { U D=0, factor=0, residue=0, period=0; };

static void keep_shorter(Entry& current, const Entry& next) {
    if (next.D && (!current.D || next.period < current.period ||
                  (next.period==current.period && next.D < current.D))) current=next;
}

static void print_entry(const Entry& e) {
    std::cout << "{\"D\":" << e.D << ",\"gcd\":" << e.factor
              << ",\"y_mod_2D\":" << e.residue << ",\"period\":" << e.period << "}";
}

int main(int argc, char** argv) {
    if (argc!=4) return 2;
    const std::string mode=argv[1];
    const bool half=mode=="half";
    const U first=std::stoull(argv[2]), last=std::stoull(argv[3]);
    if ((!half && mode!="full") || first<3 || last<first || last>1000000000000000ULL) return 2;
    const auto primes=small_primes(isqrt(last));
    const U block_size=262144;
    U tested=0, odd=0, partial=0, fingerprint=0;
    std::vector<Entry> multiples;
    Entry example;
    for (U lo=first+(3-first%4+4)%4; lo<=last; ) {
        const U length=std::min(block_size, (last-lo)/4+1), hi=lo+4*(length-1);
        std::vector<U> rem(length);
        std::vector<unsigned char> factors(length,0);
        for (U i=0; i<length; ++i) rem[i]=lo+4*i;
        // Remove every prime factor <= sqrt(hi) with its multiplicity.
        for (U p : primes) {
            if (p*p>hi) break;
            U q=(lo+p-1)/p;
            q+=(3*p%4+4-q%4)%4;
            for (U d=p*q; d<=hi; d+=4*p) {
                const U i=(d-lo)/4;
                while (rem[i]%p==0) { rem[i]/=p; ++factors[i]; }
            }
        }
        #pragma omp parallel
        {
            Entry local;
            #pragma omp for schedule(dynamic,16) reduction(+:tested,odd,partial) reduction(^:fingerprint)
            for (U i=0; i<length; ++i) {
                if (factors[i]+(rem[i]>1)!=2) continue;
                const U D=lo+4*i;
                const Result s=pell(D,half);
                ++tested;
                // The hash is a consistency check between the two algorithms.
                fingerprint ^= D*(s.residue+0x9e3779b97f4a7c15ULL) + s.period;
                if (s.residue%2) {
                    ++odd;
                    const U f=std::gcd(s.residue,D);
                    if (f>1 && f<D) { ++partial; keep_shorter(local,{D,f,s.residue,s.period}); }
                }
                if (s.residue%D==0) {
                    #pragma omp critical
                    multiples.push_back({D,D,s.residue,s.period});
                }
            }
            #pragma omp critical
            keep_shorter(example,local);
        }
        lo=hi+4;
    }
    std::sort(multiples.begin(),multiples.end(),[](const Entry& a,const Entry& b){return a.D<b.D;});
    std::cout << "{\"mode\":\"" << mode << "\",\"first\":" << first << ",\"last\":" << last
              << ",\"semiprimes\":" << tested << ",\"odd_y\":" << odd
              << ",\"odd_one_factor\":" << partial << ",\"fingerprint\":\"" << fingerprint
              << "\",\"divisible\":[";
    for (std::size_t i=0; i<multiples.size(); ++i) { if (i) std::cout << ','; print_entry(multiples[i]); }
    std::cout << "],\"short_odd_partial\":";
    if (example.D) print_entry(example); else std::cout << "null";
    std::cout << "}\n";
}
