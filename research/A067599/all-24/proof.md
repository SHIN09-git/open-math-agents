# Covering exactly 24 decimal digits for A067599

For $N=\prod_{i=1}^k p_i^{a_i}$ with increasing primes and positive
exponents, concatenate $p_1,a_1,\ldots,p_k,a_k$ in ordinary decimal
notation, writing **even the exponents one**. We check whether the
result equals $N$ at exactly 24 digits. This extends the
[all-lengths-through-23 search](../all-23/proof.md). The earlier
special three-prime search in this repository was already at 24;
we check that part again rather than relying on its report.

## 1. The digit boundary changes

Use the notation and proofs of [§§1–4 there](../all-23/proof.md).
Here $D=24$, $L=10^{24}-1$, $V(p)=10^{h(p)}$ for decimal length
$h(p)$. At most 12 blocks fit, and $2^{80}>L$. A prefix has
product $m$, encoding $e$ and width $w$. In particular any two-block
completion $q^b s^c$ with $q<s$ requires $m<10^4(e+1)$; if either
exponent is repeated then $mq<10^4(e+1)$; if both are one then
$m>100(e+1)$. The proofs use the scale ratio
$V(p)V(a)/p^a\le100$, at most $100/p$ when $a\ge2$, and
$10(eV(p)+p)+1>10(e+1)p$ for a single exponent.

The last two prime widths are both at least $h=h(q)$. Thus
$w+2h+2\le24$. Two boundary cases fall outside the old sieves:

* Three primes and $h=10$: the prefix has one block of width two.
* At least four primes and $h=9$: the prefix has exactly two
  blocks of width two each.

In both cases $s$ also has width $h$ and $b,c$ have width one.
No larger $h$ is possible. If either exponent were repeated, the
necessary upper bound $mq<10^4(e+1)$ would be impossible since
$e+1\le10^4$, $q\ge10^8$ and $m>1$. Hence $b=c=1$; $N$ ends in
1 and the earlier one-digit primes can only be 3 and 7.

## 2. Certifying the boundary directly

[verify_large.py](verify_large.py) enumerates the allowed prefixes
of §1 and all single-digit prefix exponents, retaining
$100(e+1)<m<10^4(e+1)$. For $C$ the code with $q$ and $s$ replaced
by $h$ zeros each, and $B=10^{h+2}$, the condition is

$$
 mqs=C+Bq+10s,\qquad (mq-10)(ms-B)=mC+10B.
$$

The first factor is positive, so every solution occurs among the
positive divisors of the known right side. For each divisor $v$
we test divisibility of $v+10$ by $m$ and the width of
$q=(v+10)/m$. We may then recover $s$ by the companion quotient.
Even **without** requiring primality of the two final numbers,
there is no eligible pair. The 26 prefixes cost 936 divisors in
total.

The [certificate](certificate.json) is checked as untrusted data:
the factors multiply back to each target and are proved prime by
trial division through 1,000 or recursive Lucas certificates above
that. For each such $p$, prove the complete factorization of $p-1$,
find $a^{p-1}\equiv1\bmod p$, and require
$\gcd(a^{(p-1)/v}-1,p)=1$ for every distinct prime divisor $v$
of $p-1$. Modulo each prime divisor of $p$, the order must then equal
$p-1$, forcing this divisor to be at least $p$. Thus $p$ is prime.
There are 223 nontrivial certificate nodes. No factorization package
is needed to verify the supplied data.

## 3. Ordinary width ranges

The [small engine](small.cpp) covers one or two primes, and three
with $h(q)\le9$. The [wide engine](wide.cpp) covers at least four
with $h(q)\le8$. These keep the earlier proofs of prefix viability,
the 2 and 5 tests, and monotone terminal equations. In brief:

* For one prime it divides its exponent and hence is at most 80.
  For two or three primes the first is at most 110,000, and so is
  the second of three when either final exponent repeats, as in
  the earlier §2 (these bounds are independent of $D$).
  Two final single exponents use the sieve below $10^9$.
* With at least four primes, the prefix recursion fixes the last
  exponent first. For $t$ remaining blocks, current prime lower
  bound $P$, and $f=h(c)-1$, require
  $w+t(h(P)+1)+f\le D$, $mP^{t+c-1}\le L$ and
  $mP^{c-1}<(e+1)100^t10^f$. When $c=1$ and
  $m\le10^t(e+1)$ a repetition must occur, so both product
  inequalities get a further factor $P$ on the left. These
  necessary conditions fail monotonically with increasing $P$.
  In this domain no prefix prime can reach $10^8$.
* Put $d=24-w-h-h(b)-h(c)$; we only test this exact final
  width, requiring $d\ge h$. For $B=V(b)$, $R=V(c)$ and
  $J=(e10^h+q)B+b$, the equation is
  $m q^b s^c=J10^d R+Rs+c$. For $c=1$ use
  $10J<mq^b-10<100J$ to restrict $q$, then solve for $s$ by
  integer division after the optional filter of §4. For $c\ge2$
  the ratio of the two sides grows in $q$ and in $s$ separately.
  Compare the two endpoints of
  $\max(q+1,10^{d-1})\le s\le10^d-1$ to find the admissible
  interval of $q$. A residue or bisection locates the only possible
  $s$, and the original equation is tested. Every last field is
  allowed to be composite at this stage, but the widths and order
  must hold. No integer root survives here.

For the wide search, the first 1,024 zero-based indices of the
second prime still use the two-block partition hash from the old
search (next index at most 1,024). For all later second primes
use the index plus a deterministic phase depending on the first
block, modulo the part count, independent of the second exponent.
Thus the selected subprogressions cover each eligible second prime
exactly once for each first block. A hash collision merely puts
several prefixes in one job. The schedule covers all 64 single,
16 square and 8 higher-power parts plus one small job.

## 4. Optional binary64 prefilter

The scalar path uses exact integers only. On AVX-512F/DQ systems
the production program can first estimate
$$
 s=\frac{C_0+C_1 q}{m q^b-10},\qquad
 C_0=(e10^h B+b)10^{d+1}+1,\quad C_1=B10^{d+1},
$$
when $c=1$, $b\le9$, $d\le12$. It recomputes each surviving
candidate exactly. We must ensure that no exact integer with the
specified width is lost. Here is a conservative error bound under
the documented compilation flags.

All intermediate magnitudes are normal binary64 numbers well
inside the exponent range (or an exact zero in the final distance).
Use $u=2^{-53}$ and round-to-nearest for arithmetic. Conversion of
a positive integer above the exactly representable range costs
at most $2u$ relative error, allowing either adjacent value;
$q<10^8$ converts exactly. The computed product $m q^b$ incurs
at most $(1+2u)(1+u)^9-1<12u$ relative error. Since the number
ends in 1 we have $m\ge3\cdot7$, $q\ge11$; subtraction of 10
amplifies by at most $231/221$. With its own rounding the denominator
has relative error less than $14u$. The positive numerator costs
less than $5u$ (two converted inputs, one product, one sum; no
cancellation). Thus including division the relative error is below
$24u$, for example by $(1+5u)(1+u)/(1-14u)-1<24u$ and the analogous
lower bound. Any correct $s$ here satisfies $s<10^{12}$, so the
absolute error is below $1/64$. Such an integer is exactly
representable and is the nearest integer to the estimate. The
difference from that integer is exact by subtraction of nearby
binary values. Hence rejecting distances **greater** than $1/64$
cannot remove any genuine root. With the scalar build this argument
is not needed.

## 5. Integer widths, records and controls

Codes and products are handled in unsigned 128-bit arithmetic.
Powers of ten through $10^{38}$ are tabulated; $2^{128}>3.4\cdot10^{38}$.
The earlier §5 bounds on capped powers apply with $L=10^{24}-1$,
with the following edge case spelled out. Before enforcing the
repeated-last square bound in the wide solver,
$d\le24-4-1-1-1=17$. The trial base $10^{d-1}$ is at most
$10^{16}$, but the multiplication threshold there is at most
$L/(2\cdot3\cdot5)$ because at least three distinct primes or
prime lower bounds precede the last field. A one-step overshoot
is below $10^{40}/30<2^{128}$. After this test, $d\le12$.
For the small solver the initial test $10^{d-1}\le10^{11}$
already enforces this. All other capped powers use bases below
$10^{12}$ and thresholds at most $10^{24}$. Uncapped products
in the terminal loops have already passed the corresponding
endpoint tests as in the earlier proof. In the partition function
only, unsigned wraparound is intentional.

[verify24.py](verify24.py) checks job coverage, row structure,
individual totals and the digests of the ordered transcripts.
The small-job sieve count is 50,847,534 primes below $10^9$;
the wide jobs each require 5,761,455 primes below $10^8$.
[synthetic.cpp](synthetic.cpp) checks 90 constructed terminal
equations against 839,160 brute trials. [test_mask.cpp](test_mask.cpp)
also plants 56,832 correct integer quotients into the vector filter,
7,104 in each lane. These are synthetic equations, not fixed points.

The arithmetic discussion explains coverage but the negative result
relies on actual execution. Rechecking only the records or controls
cannot replace rerunning the search. This is not independent external
review, a formal proof of the program, or a claim about 25 digits
and beyond.
