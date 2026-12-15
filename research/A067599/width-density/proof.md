# Uniform sparsity at every height for the cubic and higher cases

Write $E(n)$ for the decimal concatenation of primes and their
exponents, including ones, as in [OEIS A067599](https://oeis.org/A067599).
Let $\mathcal F$ consist of all $n\ge2$ with $E(n)=n$ having exactly
four distinct prime factors, of which the **second largest** has exponent at least
three. To avoid any ordinal ambiguity, the factorizations considered are

$$
n=p^a q^b r^c s^d,\qquad p<q<r<s,\qquad c\ge3 .
$$

Write $\ell(n)$ for the number of decimal digits. The result is

$$
\limsup_{L\to\infty}\ \sup_{A\ge0}
\frac{\#\{n\in\mathcal F:A<\ell(n)\le A+L\}}{L}
\le 0.000000906037878461100138.
\tag{1}
$$

The same bound holds with $\ell(s)$ in place of $\ell(n)$. We count
**numbers**, not just the set of occupied digit lengths. This is
unconditional but computer-assisted. It does not imply nonexistence,
an effective small-window spacing, a prime-producing conjecture or
a result for $c=1,2$. In particular one cannot apply an asymptotic
per-million rate as a hard cap in a chosen finite million-digit interval.

## 1. Complete prefix domain

Reuse [the four-prime reduction](../four-prime/proof.md) and the
[cubic range argument](../four-prime-cubic/proof.md). In particular
$d=1$, $3\le c\le7$, $a\le32$, $b\le20$, $p,q,r\ne2,5$,
$11\le r\le3265$ and $3r^{c-1}<32\cdot10^6$. Put

$$
m=p^a q^b r^c-10,\quad J=\operatorname{concat}(p,a,q,b,r,c),\quad
e=\ell(s).
$$

Necessarily
$10J<m<100J$, $\gcd(m,10J)=1$, and $ms=J10^{e+1}+1$.
For any such prefix an admissible $e$ determines **at most one** $s$.
Before the primality and ordering tests the divisibility condition is

$$
W\,10^e\equiv1\pmod m,\qquad W=m-10J .
\tag{2}
$$

Use $V(x)=10^{\ell(x)}$. The generator tests
$v^i<10^6 V(v)V(i)$ on the first two prime powers. Both are below
$10^{12}$, so we can stop when that ceiling is reached. It also
requires $3q^b r^c<3200 V(q)V(b)V(r)V(c)$, a consequence of
$(pV(a)+a+1)/p^a\le32/3$ as in the cubic note. These restrictions
are necessary for **all** five exponents $c$ considered here.

## 2. Existence of a width class without finding its first member

Factor $m$ into pairwise coprime odd prime powers $u_i$.
Let $d_i=\operatorname{ord}_{u_i}(10)$ and $D=\operatorname{lcm}_i d_i$.

**Local test.** There is a solution modulo $u_i$ iff
$W^{d_i}\equiv1\bmod u_i$. Indeed, in the units modulo $p^v=u_i$,
the polynomial $X^{d_i}-1$ has at most $d_i$ roots. To see this write
$d_i=p^j b$ with $p\nmid b$ and $j\le v-1$. Modulo $p$ there are at
most $b$ possible roots. For two roots agreeing modulo $p$, their
ratio $z$ satisfies $z^{d_i}\equiv1\bmod p^v$. If $z\not\equiv1\bmod p^v$,
then $\nu_p(z^{d_i}-1)=\nu_p(z-1)+j$: this follows by expanding the
$b$-th power and then iterating the binomial expansion of the $p$-th
power for odd $p$. So roots agreeing modulo $p$ already agree modulo
$p^{v-j}$, leaving at most $p^j$ choices per root modulo $p$.
The distinct powers of 10 supply $d_i$ roots and hence all of them.

**Compatibility.** Once the local test passes, there is one class
$e_i\bmod d_i$ solving (2) locally. To obtain its projection modulo
$w\mid d_i$ solve

$$
(10^{d_i/w})^e W^{d_i/w}=1\bmod u_i.
$$

The base has order $w$, so the projected answer is unique. For
$w=\gcd(d_i,d_j)$ require the two projected answers to coincide.
Pairwise compatibility is necessary and sufficient by the generalized
Chinese remainder theorem (or choose a largest required power of each
prime). Thus there is either no width or exactly one class modulo $D$,
prior to primality. Since $w\le\sqrt{u_i u_j}\le\sqrt m$, this test
does not need a large discrete logarithm. The same projection works
modulo the full $m$ for any later small divisor of $D$.

[The implementation](density.cpp) uses direct cycles for $w\le64$;
otherwise it tabulates the first $k=\lceil\sqrt w\rceil$ powers of the
base and compares them to $W^{d_i/w}$ times successive powers of the
$k$-th power of that base. The exponents $ak-b$ with
$1\le a\le\lceil w/k\rceil$, $0\le b<k$ cover every residue modulo $w$.
Hash collisions are settled by the actual integer keys.

**Factorization checks.** The smallest-prime-factor sieve runs through
65,536. Larger factors are recursively certified. For a prospective
prime $v$ first reject a failed base-2 Fermat test; passing it is
not enough. Factor $v-1$ recursively. For every prime divisor $b$
of $v-1$ require some $z$ with $z^{v-1}=1$ and
$z^{(v-1)/b}\ne1\bmod v$. Then the full $b$-part of $v-1$ divides the
order of this unit, hence divides $\varphi(v)$. Thus $v-1\mid\varphi(v)$,
forcing primality. A failed power test can show compositeness;
exhausting a witness budget alone aborts the run. The cycle splitter
only proposes factors: proper divisibility is checked and unresolved
splits abort. Each order $d_i$ is computed by reducing
$\varphi(u_i)$ one prime factor at a time whenever the resulting
power of 10 is still 1. If one such division fails, later reductions
at other primes cannot make it succeed.

## 3. Sieve in the width, not in the final prime

Let $H=720$, $g=\gcd(D,H)$ and $l=H/g$. Conditional on (2), the
widths modulo $H$ are exactly $e_0+g j$, $0\le j<l$, where
$0\le e_0<g$ comes from projection. Each is one class modulo
$\operatorname{lcm}(D,H)=Dl$. Choose as test primes the 2,970 primes
$P\le65536$ coprime to 10 for which

$$
h=\operatorname{ord}_P(10),\quad w=\gcd(h,H),\quad t=h/w
$$

has $t=1$ or $t$ prime. Omit tests with $P\mid m$.
We discard a width if some such $P$ divides $J10^{e+1}+1$.
It then divides $s$. This suffices for all large widths since
$s\ge10^{e-1}$; no small exceptions affect (1). The earlier
[finite bound](../four-prime-cubic/) would also exclude small widths.

For a fixed $P$, a table of the powers of 10 modulo $P$ supplies
the unique forbidden residue $a\bmod h$ when it exists:
$-10J\equiv10^{-a}\bmod P$. First require
$e_0+g j\equiv a\bmod w$. This is an empty set or a residue class
of indices $j$ modulo $w/\gcd(w,g)$ computed by ordinary inversion.
For $t=1$ all these indices die.

For prime $t$, write $s_t=t^{\nu_t(H)}$. Then $w$ has this same
$t$-part, so the one remaining condition is equality of the next
$t$-adic digit, $\lfloor e/s_t\rfloor\equiv\lfloor a/s_t\rfloor\bmod t$.
Two cases matter:

* If $t\mid D/g$, this digit is already determined by (2).
  Project to $t s_t\mid D$ to obtain it. Matching eliminates
  the indicated base classes.
* Otherwise this digit is free. Conditional on a single class modulo
  $Dl$, these digits for different such primes are independent and
  uniform over one joint period: write $e=e'+Dl k$ and observe that
  the new digit is an affine function of $k\bmod t$ with invertible
  slope $Dl/s_t$.

Thus with $B$ the surviving base indices after deterministic tests,
and $k_t(j)$ the number of **distinct** forbidden digits at prime $t$
for index $j$, the screened density for this prefix is exactly

$$
\frac{1}{Dl}\sum_{j\in B}\ \prod_t \left(1-\frac{k_t(j)}t\right).
\tag{3}
$$

The proof is also valid for $t\mid H$; a digit is not generally
the same as $a\bmod t$. We use no independence between whole prefixes
or between primes producing the same digit. Inside a fixed $t$ the
implementation sorts by digit and marks each index at most once
per digit. Weights are initialized at $10^{12}$ and rounded **up**
to the next integer after each multiplication, with zero retained
when all digits are forbidden. Deterministic exclusions set the
weight to zero in any order. The final rational bound per row is
rounded upwards at scale $10^{24}$ and then summed.

## 4. Counts, interpretation, verification

[The run output](classification.txt) has rows
$c$, width tests passed, coprime, local failure, incompatible, possible
width class, classes still possible after the sieve (counting prefixes),
pre-sieve density bound and post-sieve density bound. The last two
columns are integers in units of $10^{-24}$.

| $c$ | Coprime prefixes | Local obstruction | Incompatible | Width class | Survive selected tests |
|---:|---:|---:|---:|---:|---:|
| 3 | 2112301 | 1766808 | 184765 | 160728 | 94675 |
| 4 | 3394 | 2515 | 414 | 465 | 234 |
| 5 | 110 | 74 | 10 | 26 | 13 |
| 6 | 25 | 19 | 3 | 3 | 2 |
| 7 | 2 | 1 | 1 | 0 | 0 |

The post-sieve count here is relative to these 2,970 primes with the specified period condition and the exclusion of primes dividing $m$. It need not be smaller for every $c$ than the [other finite sieve](../four-prime-widths/) using a different test set. This estimate does not require combining the two.

Summing the last column in [report.json](report.json) proves (1).
In detail, each prefix has periodic admissible widths after the
stated tests. For any interval of length $L$, a periodic set of
density $\rho$ and period $P$ contributes at most $\rho L+O(P)$,
uniformly in its translation. There are only finitely many prefixes
and each width gives at most one number for its prefix. Replacing
$e$ by $\ell(n)=e+1+\ell(J)$ only shifts the interval for that
prefix. Dividing by $L$ and taking the upper limit proves the claim.
The periods can be very large; no practical error constant for a
short interval is intended.

The raw prefix product fits unsigned 128 bits:
$p^a,q^b<10^{12}$ and $r^c<4\cdot10^{10}$; $J<10^{17}$.
The checker requires $m<2^{56}$. Products in modular arithmetic use
128 bits. The cycle-splitting and order calculations are on integers
no larger than $m$, and the lcm of component orders is at most their
product, below $m$. A digit update multiplies at most $10^{12}$ by
a prime below $2^{16}$; base sums are at most $720\cdot10^{12}$.
The final calculations use 128 bits: the scaled numerator per row is
at most $720\cdot10^{24}$, and even summing a full unit of density
for every prefix is below $3\cdot10^{30}$ at the final scale.

[Additional checks](audit.py) test small units by direct cycles, compare
against prior width certificates, and independently evaluate (3)
with exact fractions on a sample. For the latter, given an actual
solution $e'$ modulo $D$, independently write
$e=e'+D i+Dl j$, $0\le i<l$. For each prime solve the restriction on
$j$ directly from $10^{Dl}\bmod P$; no projected-digit formula from the
C++ implementation is used. The permissible outward rounding error
is at most the number of tests per base index at scale $10^{12}$.
These checks do not replace complete enumeration or constitute formal
verification. No priority claim or outside review is implied.
