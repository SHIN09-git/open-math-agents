# An unrestricted finite search for decimal prime/exponent fixed points

For $n=\prod_{i=1}^k p_i^{a_i}$ in increasing prime order, let $E(n)$
concatenate the decimal encodings of $p_1,a_1,\ldots,p_k,a_k$, **including
every exponent one**. This is [OEIS A067599](https://oeis.org/A067599).
We search for $n=E(n)$ with $2\le n<10^{23}$. The output is a finite
exclusion across **all** numbers of distinct prime factors. The previous
[search in this repository](../README.md) gave an unrestricted $10^{18}$
bound and a stronger, separate three-prime result through 24 digits.
We use neither its output nor its Lean theorems to prune the present
search. The prefix idea, terminal-power equation, and observation about
a tail of single exponents are adapted from that work. We make no claim
of priority and do not settle existence at arbitrary length.

## 1. Common constraints

Write $D=23$, $L=10^D-1$, $h(v)$ for decimal digit length, and
$V(v)=10^{h(v)}$. Each prime-power block has scale $V(p)V(a)$ and
code $pV(a)+a$. Appending it to a prefix with product $m$, code $e$,
and width $w$ gives
$$
m'=mp^a,\qquad e'=(eV(p)+p)V(a)+a,\qquad
w'=w+h(p)+h(a).
$$
The empty prefix is $(m,e,w)=(1,0,0)$. Exponents greater than 80 are
impossible since $2^{80}>L$. At most 11 prime-power blocks fit.

For any block with $1\le a\le80$,
$$
\frac{V(p)V(a)}{p^a}\le100,\qquad
\frac{V(p)V(a)}{p^a}\le\frac{100}{p}\quad(a\ge2).
$$
Indeed $V(p)\le10p$. For $2\le a\le9$, $V(a)=10$; for
$10\le a\le80$, $V(a)=100\le10p^{a-2}$. If $t$ blocks remain,
the final code is strictly less than $e+1$ times the product of
their scales. Hence $m<100^t(e+1)$ is necessary, with an additional
factor $1/P$ on the right if any remaining prime is repeated and
all remaining primes are at least $P$.

In the other direction, after appending a block of exponent one,
$$
10(eV(p)+p)+1>10(e+1)p.
$$
Iterating, an all-single tail of $t$ blocks would require
$m>10^t(e+1)$. Whenever this fails, a repeated prime is compulsory.

## 2. One to three prime factors

[small.cpp](small.cpp) does not depend on the four-or-more search.

* With one prime $p^a=pV(a)+a$, so $p$ divides $a$ and $p\le80$.
* With two or three primes write $m=p^a$ and $e=pV(a)+a$.
  Section 1 gives $m<10^4(e+1)$. For $a=2$ and $p\ge3$ this
  implies $p<10^4(10+3/p)\le110000$; $p=2$ is automatic.
  For $a\ge3$, $p^2<10^4(100+81/p)$ suffices.
  If $a=1$, some later prime is repeated, so the next prime
  $q<10^4(e+1)/m\le110000$. Thus the leading prime always fits
  the loop. Here $(e+1)/m\le11$ for all $a$: equality can occur
  for $a=1$; use $(10p+10)/p^2$ for $2\le a\le9$ and
  $(100p+81)/p^{10}$ thereafter.
* In a three-prime solution with at least one repeated prime among
  the last two, $mq<10^4(e+1)$ and $mq^3\le L$. Thus $q\le110000$.
  Loop over these $q$ and the middle exponents, insisting on a
  repeated last prime if the middle exponent is one. For two single
  exponents at the end, the only additional tests are
  $100(e+1)<m<10^4(e+1)$ and $p\notin\{2,5\}$, since the last
  digit is one. All possible middle primes have at most nine digits:
  $2+2h(q)+2\le23$. The sieve below $10^9$ covers them.

It remains to solve for a final prime $s$ after the known prefix
$(m,e,w)$. With exponent $c$, $R=V(c)$, and $d=h(s)$, the equation is
$$
m s^c=e\,10^d R+Rs+c.
$$
For $c=1$ use division by $m-10$. The necessary strict inequalities
$10e<m-10<100e$ follow by dividing $e10^{d+1}+1$ by $s$ and using
$10^{d-1}\le s<10^d$, integrality, and $s>1$. This also rules
out a zero or negative denominator. For $c\ge2$ the ratio of the
left side to the right side increases strictly in $s$. Search for
the first integer at which the left side reaches the right side by
bisection in each possible digit range with $s$ above the previous
prime. Check equality there. A root must have $s\ge P$ with $P$ the
previous prime plus one, $mP<100(e+1)$, $ms^2\le L$, and
$c\equiv m\bmod 2$ since $s$ is odd.

## 3. At least four primes

[wide.cpp](wide.cpp) separates the **last two** primes from the
prefix, rather than looping over the entire penultimate prime range.
It fixes the final exponent $c$ first. Let $f=h(c)-1$. For a candidate
prefix and a lower bound $P$ on the remaining primes, the function
*viable* tests each feasible remaining block count $t$. It requires
$$
w+t(h(P)+1)+f\le D,\quad
mP^{t+c-1}\le L,\quad
mP^{c-1}<(e+1)100^t10^f.
$$
For the last inequality, keep the factor $P^{1-c}$ from the final
block instead of using the cruder repeated-prime bound, and use
§1 on the preceding blocks. If $c=1$ and $m\le10^t(e+1)$, instead
put an extra $P$ on the left of **both** product inequalities by §1.
Failure for every $t$ remains failure for any larger $P$.

The recursion always leaves at least two blocks for the terminal solver.
When testing a prime for inclusion in the prefix there must still be
at least three blocks including that one, and at least four blocks
overall. The actual prime can be used as the tentative lower bound both
before appending and afterwards. Width and product cutoffs in exponent
loops are monotone. The penultimate prime has at most eight digits
since $4+2h(q)+2\le23$, so a sieve below $10^8$ covers the entire
prefix and this prime. An extra sentinel is never a candidate: no
penultimate nine-digit prime fits.

Membership of 2 and 5 among the primes is determined by divisibility
of $c$ by 2 and 5. With four or more distinct primes, 2 can only be
first and 5 cannot be last. With 2 present and last prime odd,
the exponent of 2 is exactly one iff
$c+2{\bf1}_{c<10}\equiv2\pmod4$. These checks are optional necessary
conditions. Each prefix with two blocks determines a single partition
via a fixed function of $(m,e)$ with unsigned 64-bit wraparound.
This is assignment to buckets, **not** duplicate elimination: different
prefixes in the same bucket are all processed. All buckets are run.

## 4. The last two blocks

Use $q^b s^c$, $q<s$, $h=h(q)$, $d=h(s)$, $B=V(b)$, $R=V(c)$ and
$$
A=e\,10^hB+b,\qquad J=A+Bq.
$$
The fixed point equation is
$$
m q^b s^c=J\,10^d R+Rs+c.                 \tag{1}
$$

### Single last prime

If $c=1$, (1) gives
$$
(mq^b-10)s=J\,10^{d+1}+1,\qquad
10J<mq^b-10<100J .
$$
For fixed $h,b$, these strict inequalities yield one candidate interval
in $q$ independent of $d$. Indeed $q^b/(u+v q)$ increases strictly
for $u,v>0$. For $b=1$, §1 requires $m>100(e+1)>1000$, since the
prefix has two or more blocks. The exact integer interval is then
$$
\left\lfloor\frac{10A+10}{m-100}\right\rfloor+1\le q\le
\left\lfloor\frac{100A+9}{m-1000}\right\rfloor .
$$
Here $B=10$. For $b>1$ find the first $q$ with $mq^b>10J+10$
and exclude all $q$ at and beyond the first with $mq^b>100J+9$.
Intersect with the digit and ordering constraints, then use the sieve
to enumerate primes in the resulting interval. For every allowed $d$
test divisibility and the size and order of the actual quotient $s$.

For the lower end $a$ of the $q$ search, $a\ge11$: 2 and 5 are absent,
and at least two primes precede $q$. If $ma^b\ge(e+1)10^h B\cdot100$
there is no solution for this or a larger $b$, since $J+1\le(e+1)10^hB$
and increasing $b$ increases $B$ by a factor of at most 10.

### Repeated last prime

For $c\ge2$, in every feasible digit range put
$\ell(q)=\max(10^{d-1},q+1)$ and $u=10^d-1$. Restrict $q<u$.
The ratio of the two sides of (1) increases strictly in $q$ for fixed
$s$ and in $s$ for fixed $q$, by the same positive affine denominator
argument. Find the first $q$ with left side at least right at $s=u$,
and exclude all $q$ from the first with left side strictly larger at
$s=\ell(q)$. The latter predicate is monotone since $\ell$ is
nondecreasing. Enumerate the primes in the remaining interval.

For each such $q$ define $M=m q^b$ and $K=J\,10^dR+c$. If $M>Ru$,
then $0<Rs<M$ and $Rs=M-(K\bmod M)$ is the only possibility. Otherwise
use the same first-reaching bisection in $s$ as in §2. In both cases
check the original equality exactly. Neither terminal solver assumes
an integer root is prime.

## 5. Arithmetic, output and tests

Both searches use unsigned 128-bit arithmetic for products, powers
and encoded values. Every constructed final code is below $10^{23}$.
Capped powers return *cap plus one* as soon as they exceed their
threshold; the previous value is at most the cap. In a comparison a
capped denominator can replace an oversized power since its numerator
is at most the cap. Power thresholds are at most $10^{23}$; current
prime bases are at most $10^9$ except in the last field. For the only
large attempted power before enforcing the square bound, the wide
solver has $d\le23-4-1-1-1=16$ and tests $10^{d-1}\le10^{15}$.
The small solver enforces $10^{d-1}\le10^{11}$ first. After the square
test all repeated last bases are below $10^{12}$. Thus temporary
products stay below $10^{38}+1<2^{128}$. Direct uncapped powers of $q$
are formed only after the interval checks bound them: in the single
case $mq^b<100J+10$; in the repeated case $mq^b\ell(q)^c$ is at most
the code at $\ell(q)$. For earlier cutoffs a further multiply by a
prefix prime is at most $10^9$ times the previous bound. Powers of ten
are tabulated through $10^{38}$. The two sieve loops compute the test
$i^2$ in 64 bits before narrowing where it fits. Partition hash
wraparound has no effect on the mathematical comparisons.

The three-piece log ([00](coverage-00.txt), [01](coverage-01.txt),
[02](coverage-02.txt)) retains all 45 job outputs. One integer
root survives before checking the last prime:
$$
2^5\cdot9^2=2592 .
$$
This is **not** a valid representation, since $9=3^2$ is not prime.
There are no wide-solver hits. [verify.py](verify.py) checks the full
job list, per-job syntax and summary totals, the composite exception
and byte-for-byte agreement with the published reports when given
fresh outputs. It is not a verifier of the branch coverage by itself.

[synthetic.cpp](synthetic.cpp) additionally forces successful terminal
equations with prefix data not required to be genuine encodings.
It chooses an intended $q,s,b,c$ then solves a linear congruence modulo
$10^6$ for $m$ and obtains $e$ by division. The artificial prefixes and
the integer bases (including a composite one) exercise both positive
and negative paths. For all 90 cases, brute force over the two last
fields agrees with the optimized solvers on the number of admissible
trials and integer roots. The 90 synthetic matches are **not fixed
points**. These tests and the ledger are diagnostics, not a second
full search or a formal proof.
