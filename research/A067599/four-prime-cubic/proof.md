# The cubic penultimate exponent: a bounded-width exclusion

For a fixed point of [OEIS A067599](https://oeis.org/A067599) with
four distinct prime factors $p<q<r<s$, assume the exponent of $r$
is **three**. Write $e$ for the number of decimal digits of $s$.

**Computer-assisted result.** Necessarily $e\ge6{,}562{,}317$. In fact
through $2^{24}-1=16{,}777{,}215$ digits there are only **four** cases
not excluded by the tests here. With $J,m$ as below they are:

| $e$ | $J$ | $m$ | $(p,a,q,b,r)$ |
|---:|---:|---:|:---|
| 6,562,317 | 3173473 | 106833857 | (3,1,7,3,47) |
| 10,054,205 | 32711793 | 361326347 | (3,2,7,1,179) |
| 10,691,330 | 3173433 | 81812693 | (3,1,7,3,43) |
| 16,600,553 | 3572193 | 81670103 | (3,5,7,2,19) |

These are integer quotients whose primality is **not established**.
This is not a proof that any fixed point exists. Combining the stated
lower bound with [the higher-exponent result](../four-prime-widths/proof.md)
gives $e\ge6{,}562{,}317$ whenever the penultimate exponent is **at least
three**. No such bound is derived here for exponents one or two.

## 1. A finite search box

By [the four-prime theorem, §§2 and 5](../four-prime/proof.md) the
last prime has exponent one. A fixed point in this case is precisely

$$
n=p^a q^b r^3 s,\qquad
m=p^a q^b r^3-10,\qquad
J=\operatorname{concat}(p,a,q,b,r,3),\qquad
ms=J10^{e+1}+1.
\tag{1}
$$

We need $s>r$ prime. The decimal width gives
$10J<m<100J$ and $\gcd(10J,m)=1$. The earlier range argument gives
$3r^2<32\cdot10^6$, so $11\le r\le3265$. None of the primes is
2 or 5. The exponent bounds $1\le a\le32$, $1\le b\le20$ and the
necessary per-block inequalities
$v^i<10^6 D(v)D(i)$ apply, where $D(x)=10^{\mathrm{digits}(x)}$.
Apply the latter inequalities to the first two prime powers.
Since $D(v)\le10^4$ here and $D(i)\le100$, powers at or above
$10^{12}$ can be discarded together with all succeeding exponents
of that base.

The scan skips some impossible second blocks before trying the
leading field. Let $A=pD(a)+a$, $U=D(q)D(b)$, $V=D(r)D(3)$. From
$J<(A+1)UV$ and $m<100J$ we have

$$
p^a q^b r^3=m+10<100(A+1)UV.
$$

Using $(A+1)/p^a\le32/3$ as in the previous proof gives
$3q^b r^3<3200UV$. This early rejection is thus necessary. The full
width inequalities leave 2,246,520 prefixes; requiring coprimality
leaves 2,112,301.

## 2. All widths in one square search

Fix one such prefix. Put $B=4096$. Every width $0\le e<B^2$ has
the unique representation $e=kB-j-1$, $1\le k\le B$,
$0\le j<B$. As $m$ is coprime to 10, (1) has an integer quotient iff

$$
J10^{kB}\equiv-10^j\pmod m .
\tag{2}
$$

We store the right-hand residues in a chained hash table **including
all repeated entries**. Repeated multiplication by $10^B\bmod m$
gives the left-hand residues. All hits must match in full, so hash
collisions cannot introduce or conceal a solution. The exponent
formula visits every width once; only 0 and 1 are disregarded since
$s>r\ge11$.

The result is 63 matches. To check the implementation bounds:

* $J$ has at most 17 digits, $10J<10^{18}$ and $100J<10^{19}<2^{64}$.
  The strict width test is performed before narrowing $m$ to 64 bits.
* The two prefix powers are below $10^{12}$ each and $r^3<4\cdot10^{10}$.
  Their product fits unsigned 128 bits. The early tests use 128 bits
  wherever necessary. A further guard checks $m<2^{56}$ throughout
  the width search. The maximum observed modulus is
  $17{,}478{,}404{,}465{,}388{,}039$.
* The baby step multiplies a reduced value by 10; the giant step
  multiplies two values below $2^{56}$ using unsigned 128 bits.
  Wraparound occurs intentionally only in the 64-bit hash **key**,
  never in the tested congruence.

The file [matches.txt](matches.txt) stores $p,a,q,b,r,e,J,m$.
Rebuilding this file with [scan.cpp](scan.cpp) is the exhaustive step.
Inspecting its rows or comparing a digest alone does not prove
completeness.

## 3. Checking the divisors

[The factor list](factors.txt) contains $e,J,m,v$ for 59 matches.
For each the exact integer verifier checks

$$
10<e,\qquad 1<v<2^{32},\qquad J10^{e+1}+1\equiv0\pmod{m\,v}.
$$

Since (1) gives exactly $e$ digits for the quotient under the strict
width bounds, these divisors are proper. The check modulo the product
avoids any assumption that $v$ is coprime to $m$. It does not need
$v$ prime. The witnesses can be found by ordinary small-prime trial
division of the congruence. For example the first match at 92,788
digits has a divisor 3.

The separate [Python verifier](verify_matches.py) uses unbounded
integers to recompute every displayed match and proper-divisor check.
It also confirms that what is left is exactly the four rows above.
The full result rests on both the enumeration and these checks, and
is not a Lean proof.
