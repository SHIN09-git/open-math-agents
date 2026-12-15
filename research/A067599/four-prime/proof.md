# Four distinct primes: the greatest prime is a singleton

For $n\ge 2$, let $E(n)$ be the decimal concatenation of each
prime and its exponent, in increasing prime order, including exponents
of one. This is the convention of [OEIS A067599](https://oeis.org/A067599)
and the [parent research note](../README.md).

## 1. Result

**Theorem (computer-assisted).** Let $p<q<r<s$ be primes and
$a,b,c,d$ positive integers. Set
$n=p^a q^b r^c s^d$, $M=p^a q^b r^c$, and let $J$ concatenate
$p,a,q,b,r,c$. If $e$ is the number of digits of $s$, then

$$
\boxed{\quad E(n)=n\quad\Longleftrightarrow\quad
 d=1\quad\text{and}\quad (M-10)s=10J\,10^e+1.\quad}
\tag{1}
$$

This extends the analogous [three-prime statement](../ThreePrimeTail.lean)
to four primes. The new finite step is checked by two integer programs,
**not** by Lean. There is no size restriction on $n$.
We give no prime witness, and do not exclude the cases with $d=1$.

When $d=1$ the equation is just decimal expansion in both directions.
The issue is to exclude $d\ge2$. In that case $n$ must be divisible
by $s^d$. Instead of guessing both middle primes we recover the two
decimal fields from one arithmetic progression modulo $s^d$. An
independent check solves for the quotient modulo a power of ten.

## 2. A finite domain when the last prime repeats

Write $D(z)=10^{\mathrm{digits}(z)}$ for positive integers $z$.
Use $P,Q,R,S$ for $D(p),D(q),D(r),D(s)$ and $B,C,D$ for
$D(b),D(c),D(d)$, respectively, with $D$ without argument denoting
the last scale only. Since $D(e)\le10e\le10v^{e-1}$ for $v\ge2$,

$$
\frac{D(v)D(e)}{v^e}\le100.
$$

At a fixed point the product of the four such ratios is strictly
greater than one: the decimal integer lies strictly below its full
block scale. Each factor therefore exceeds $10^{-6}$, so

$$
v^e<10^6 D(v)D(e),\qquad v^{e-1}<10^7D(e)\le10^8 e.
\tag{2}
$$

For the respective minimum bases $2,3,5,7$, the last inequality
fails already at exponents $33,21,15,12$ and thereafter by monotonicity
of $v^{e-1}/e$. In particular our possibly loose bounds are

$$
a\le32,\quad b\le20,\quad c\le14,\quad d\le11 .
$$

If $3\le d\le9$ then $s^2<10^8$, hence $s<10000$; if
$10\le d\le11$ then $s^9<10^9$.

For $d=2$ the number ends in 2 and is even, so $p=2$.
Its last two digits are the final digit of the odd prime $s$
followed by 2. Thus $4\mid n$, forcing $a\ge2$.
Let $h=p^a$, $A=p D(a)+a$. The leading block now gives

$$
h q^b r^c s^d < (A+1) Q B R C S D .
\tag{3}
$$

For $p=2$, $2\le a\le32$, we have $(A+1)/h\le23/4$
(the one-digit maximum is at 2; for two digits use $233/1024$).
For $d=2$, (3) and the two middle ratios at most 100 give

$$
(S/10)^2\le s^2 < 575000 S.
$$

Hence $S<57500000$, so $S\le10^7$ and $s<2398000$.
The sieve limit of the main program is inclusive and a little larger
than required. These restrictions concern only the repeated last prime.

## 3. Lifting middle fields instead of guessing both primes

For fixed leading prime and exponent, prescribed decimal scales and
middle and final exponents, and a chosen last prime, set

$$
U=C S D,\quad W=q B R+r,\quad
N_0=(((A Q B+b)R)C+c)S D+sD+d.
$$

Then the encoded integer is precisely

$$
N=N_0+U W.
$$

Since $s\ge7$ is prime and $U$ is a power of ten, $s^d\mid N$
is equivalent to one class

$$
W\equiv -N_0 U^{-1}\pmod{s^d}.
\tag{4}
$$

Also $\gcd(h,U)\mid N_0$ is necessary. A legal $W$ decodes by
ordinary division by $BR$: the quotient is $q$, and the remainder
is $r$ since $0<r<R$. For fixed $b$, the number of lifts in (4)
for each choice of the other data is uniformly bounded: $W< sBR+R$
and $R\le10r<10s$, while $s^d\ge s^2$. This is the saving over
looping through many primes in two fields.

[search.py](search.py) enumerates this finite domain:

1. Take $d=2,\ldots,11$ and the maximum last prime from §2 and (2).
   If $d$ is even the first prime is 2; if odd it is an odd prime
   below that maximum. A first prime 5 requires $5\mid d$.
   Loop over $a$ and all nondecreasing prime widths from the first
   width to the possible last width.
2. Put $q_0=\max(p+1,Q/10)$, $r_0=\max(q_0+1,R/10)$,
   $s_0=\max(7,r_0+1,S/10)$. Reject out-of-width endpoints.
   Apply (2) using lower bases on the left and the chosen scales on
   the right. For not-yet-chosen exponents use
   $q^b/B\ge q_0/10$ and $r^c/C\ge r_0/10$ in (3).
   For each $b,c$ retain only last primes satisfying
   $h q_0^b r_0^c s^d<(A+1)Q B R C S D$. Integer roots and
   bisection implement the upper cutoff.
3. After the gcd check enumerate (4) from $q_0 BR+r_0$ through
   $\min(Q-1,s-2)BR+\min(R-1,s-1)$. This contains every legal
   encoding. Check the decoded ranges, order and primality.
   Construct the full decimal string independently and check
   $N=N_0+UW$ and $s^d\mid N$, then compare $N$ with the full
   product.

All primes are from the ordinary sieve of Eratosthenes. Arithmetic
uses Python integers only. The certificate is the exhaustive run,
not merely a hash of the final list.

## 4. A second enumeration on the other side of the equation

[check_suffix.py](check_suffix.py) is independent of the main script.
It uses a linear sieve to $9999999$, tests up to seven digits of $s$ for
$d=2$ and up to four digits for $d\ge3$, and bounds the size by
$(p+1)D(a)Q B R C S D$, using only the leading prime. This admits
extra cases. It uses the same lower-width inequalities for pruning
but does not use the individual block-ratio test in generating the
search. For a fixed $d$ the list of $s^d$ is sorted and bisection
uses the weaker size bound.

Let $K=n/s^d$. The rightmost decimal suffix $c,s,d$ forces

$$
K\equiv ((c S+s)D+d)(s^d)^{-1}\pmod{C S D}.
\tag{5}
$$

The lower and upper encoded values use $q_0,r_0$ and
$\min(Q-1,s-2),\min(R-1,s-1)$ respectively. Divide the bounds by
$s^d$, rounding inward to integers, and enumerate (5).
Reject $h\nmid K$. Reconstruct $N=Ks^d$ and read the two
middle-prime fields from its decimal expansion. Check order, prime
flags, the exact decimal string and $K=h q^b r^c$.

| Enumeration | Last-prime entries with repetitions across parameters | Lifts | Full product checks | Equalities |
|---|---:|---:|---:|---:|
| Middle fields mod $s^d$ | 7,703,422 | 12,686,673 | 892 | 0 |
| Quotient mod $C S D$ | 9,405,360 | 25,284,385 | 1,005 | 0 |

The raw counts intentionally differ. To compare like with like, in
the main enumeration require additionally $h\mid N/s^d$. In the
suffix enumeration apply the first program's stronger leading-block
and individual lower-base filters at the final product checks.
After both sets of restrictions the sorted lists of 856
$(p,a,q,b,r,c,s,d)$ tuples give the same SHA-256 digest on compact
JSON. See [counts.json](counts.json) and [suffix.json](suffix.json).
Each program would stop on any actual equality. Together with the
range proof, this excludes $d\ge2$ and proves (1).

## 5. What remains

For $d=1$ a fixed point ends in 1, so none of the primes is 2 or 5.
Let $m=M-10$. The decimal width in (1) forces
$10J<m<100J$: the lower endpoint follows from $s<10^e$ and the upper
from $s\ge10^{e-1}$, $e\ge2$, and $m$ coprime to 10.
Necessarily $\gcd(m,10J)=1$. For any given admissible prefix the
final widths, before testing $s>r$ and primality, are empty or one
congruence class modulo $\operatorname{ord}_m(10)$, since

$$
10^e\equiv -(10J)^{-1}\pmod m .
$$

Conversely the quotient in (1) then has exactly $e$ digits by the
strict inequalities for $m$. This reduces each fixed prefix to a
prime-value problem, not a proof that a prime occurs.

One further size restriction helps reduce the next search. With
$p\ge3,q\ge7,r\ge11$, the bound
$(A+1)/h\le 10+2/3$ follows from $D(a)\le10a$ and
$(a+1)/p^a\le2/3$. Divide (3) by the other factors, using
$QB/q^b\le100$, $R/r\le10$ and $S D/s\le100$. Thus

$$
r^{c-1}<\frac{32}{3}\,10^5 D(c).
$$

For $8\le c\le14$ this fails already at $r=11$ (check the one-
and two-digit ranges separately). Therefore $c\le7$.
In particular $c\ge4$ implies $r\le220$. The cases with $c=1$
have no final width bound here.

### Context

The terminal-singleton equation is standard in this project, not new
here. The point is the four-prime **exclusion** of larger final
exponents via the two modular lifts. See the [earlier project
notes and prior-search credits](../README.md), the related
[three-prime reduction](https://github.com/lefttosolve2/open-math-agents/pull/24773)
and [H2](https://github.com/lefttosolve2/open-math-agents/pull/29492).
This does not solve the separate three-prime H1 prime-progression
question, or the general existence problem. No priority or formal
verification claim is made.
