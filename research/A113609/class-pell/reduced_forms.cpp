#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using Int = std::int64_t;

static Int square_root(Int n) {
    Int r = static_cast<Int>(std::sqrt(static_cast<long double>(n)));
    while ((r + 1) * (r + 1) <= n) ++r;
    while (r * r > n) --r;
    return r;
}

static Int mod(Int n, Int m) {
    const Int r = n % m;
    return r < 0 ? r + m : r;
}

static Int power_mod(Int a, Int n, Int m) {
    Int v = 1;
    for (; n; n /= 2, a = a * a % m)
        if (n % 2) v = v * a % m;
    return v;
}

static Int inverse(Int a, Int m) {
    Int u = m, v = a % m, s = 0, t = 1;
    while (v) {
        const Int k = u / v, r = u - k * v, z = s - k * t;
        u = v; v = r; s = t; t = z;
    }
    if (u != 1) throw std::logic_error("noninvertible residue");
    return mod(s, m);
}

// A square root of a nonzero residue modulo an odd prime, or -1 if none.
static Int tonelli(Int a, Int q) {
    if (power_mod(a, (q - 1) / 2, q) != 1) return -1;
    if (q % 4 == 3) return power_mod(a, (q + 1) / 4, q);
    Int odd = q - 1, s = 0;
    while (odd % 2 == 0) { odd /= 2; ++s; }
    Int z = 2;
    while (power_mod(z, (q - 1) / 2, q) == 1) ++z;
    Int c = power_mod(z, odd, q), t = power_mod(a, odd, q);
    Int x = power_mod(a, (odd + 1) / 2, q);
    while (t != 1) {
        Int v = t, i = 0;
        while (v != 1 && i < s) { v = v * v % q; ++i; }
        if (i == s) throw std::logic_error("invalid Tonelli-Shanks step");
        const Int b = power_mod(c, Int(1) << (s - i - 1), q);
        x = x * b % q;
        c = b * b % q;
        t = t * c % q;
        s = i;
    }
    return x;
}

struct PrimePower { Int modulus, root; };
struct Factor { Int prime; std::vector<PrimePower> powers; };

class ReducedForms {
    Int p, bound, count = 0;
    std::vector<Factor> factors;

    void prepare() {
        std::vector<bool> prime(bound + 1, true);
        for (Int q = 2; q * q <= bound; ++q)
            if (prime[q])
                for (Int k = q * q; k <= bound; k += q) prime[k] = false;
        // At 2 the sole root is 0 mod 2 and there is no root mod 4.
        factors.push_back({2, {{2, 0}}});
        // Both tabulated primes p exceed bound, so odd q below give simple roots.
        for (Int q = 3; q <= bound; q += 2) {
            if (!prime[q]) continue;
            Int root = tonelli(mod(-2 * p, q), q);
            if (root < 0) continue;
            Factor factor{q, {}};
            for (Int s = q;; s *= q) {
                if ((root * root + 2 * p) % s) throw std::logic_error("invalid lifted root");
                factor.powers.push_back({s, root});
                if (s > bound / q) break;
                const Int quotient = (root * root + 2 * p) / s;
                const Int k = mod(-quotient, q) * inverse(2 * root, q) % q;
                root += s * k;
            }
            factors.push_back(std::move(factor));
        }
    }

    // h is the representative in [0,A) of a root h² = -2p mod A.
    void visit(Int A, Int h, std::size_t first) {
        const bool negative = 2 * h > A;
        const Int magnitude = negative ? A - h : h;
        const Int n = magnitude * magnitude + 2 * p;
        if (n % A) throw std::logic_error("invalid CRT root");
        if (A * A < n || (A * A == n && !negative)) ++count;
        for (std::size_t i = first; i < factors.size() && factors[i].prime <= bound / A; ++i) {
            for (const auto& power : factors[i].powers) {
                const Int s = power.modulus;
                if (s > bound / A) break;
                const Int inv = inverse(A, s);
                auto extend = [&](Int r) {
                    const Int k = mod(r - h, s) * inv % s;
                    visit(A * s, h + A * k, i + 1);
                };
                extend(power.root);
                if (s != 2) extend(s - power.root);
            }
        }
    }

public:
    explicit ReducedForms(Int lower_prime) : p(lower_prime), bound(square_root(8 * p / 3)) {}
    Int run() {
        prepare();
        visit(1, 0, 0);
        return count;
    }
};

int main() {
    for (Int p : {330623LL, 39028039587479LL})
        std::cout << "p=" << p << " h(-8p)=" << ReducedForms(p).run() << std::endl;
}
