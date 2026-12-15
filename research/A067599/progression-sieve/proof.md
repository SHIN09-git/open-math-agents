# A progression sieve and a reflection argument for R2.H1

The [R2 reduction](https://github.com/lefttosolve2/open-math-agents/pull/24773)
of the [A067599 fixed-point question](https://oeis.org/A067599) includes
an existence hypothesis, H1. Set

$$
D=83339,\qquad d_t=12460+83338t,\qquad
N_t=\frac{35730\cdot10^{d_t}+1}{D},\quad t=0,1,\ldots.
\tag{1}
$$

H1 asks if **some** $t\ge2$ gives a prime. We do **not** settle it.
The results below control which indices could work; they do not
assert that any survivor is prime or that all terms are composite.
The congruences $35730\cdot 10^{12460}\equiv-1$ and
$10^{83338}\equiv1$ modulo $D$ are verified by modular exponentiation,
so all $N_t$ are integers. They increase strictly and have $d_t$
digits, since $1/10<35730/D<1$ and the extra unit does not change
these width bounds.

## 1. Certified exclusions, with no analytic hypothesis

1. $N_2$ is a 179,136-digit composite divisible by 5843.
   The supplied list gives proper divisors at **58 of the 65 indices**
   from 0 to 64 inclusive. Its unlisted indices are
   $3,4,5,10,39,42,46$. This is a statement about this list only.
2. The set of $t$ for which $N_t$ is composite has **lower natural
   density greater than 0.7535**. Equivalently prime indices have
   upper natural density less than 0.2465. This bound is not a sample
   proportion: it uses a finite, periodic union, valid at every height.
3. For every positive $K,L$, a positive-density progression of starting
   indices gives runs of length $L$ in which **each** term has at least
   $K$ distinct prime divisors. In particular there are arbitrarily
   long gaps without a prime term.

### Divisor checks

A proposed divisor $p$ needs only

$$
1<p<2^{32}<N_0,\qquad (p,D)=1,\qquad
35730\cdot10^{d_t}+1\equiv0\pmod p.
$$

If also $10^{83338m}\equiv1\pmod p$ and $0\le t<m$, then $p$ is a
proper divisor throughout $t+m\mathbb Z_{\ge0}$. This does not require
$p$ prime, $m$ minimal or the list complete. The short list in
[factors.txt](factors.txt) is checked directly and is not used to
obtain the density bound.

For the periodic cover we look at candidate primes
$p\le 2{,}000{,}000$ with $(p,10\cdot3573D)=1$. Reduce $p-1$ by its
prime factors to find a period $m$ of $10^{83338}$ modulo $p$. Use
baby-step giant-step to propose a residue solving (1) modulo $p$,
with the restriction on $m$ below. Every row is rechecked by the
direct divisibility and periodicity tests. This gives 22,421 rows.

### Counting the union without building its huge period

Take $M=720720$. For each progression $(m,t)$ set
$g=\gcd(m,M)$, $h=m/g$. Keep only $h=1$ or prime $h$. Primality of
these **auxiliary** $h>1$ is required and is checked by trial division.
First condition on a base residue $r\bmod M$. A row with $h=1$ removes
the entire base class if $r\equiv t\pmod m$. These rows alone remove
317,467 base classes.

For prime $h$, put $b_h=h^{v_h(M)}$, also allowing $b_h=1$. A row can
remove indices in the base class only when $r\equiv t\pmod g$. In
this case it removes exactly those indices $u$ satisfying the extra
digit test

$$
\lfloor u/b_h\rfloor\equiv\lfloor t/b_h\rfloor\pmod h.
$$

Indeed $v_h(m)=v_h(M)+1$, and at every other prime the needed powers
already divide $M$. In particular the formula works even if $h\mid M$;
using just $t\bmod h$ for the new digit in that case would be wrong.
For fixed $r$, over a full period $M\prod_h h$, the new digits for
distinct $h$ are independent and uniform by the Chinese remainder
theorem. Equivalently set $u=r+Mj$: the $h$-digit is a translate of
the invertible multiple $(M/b_h)j$ modulo $h$.

Let $k_h(r)$ count **distinct** forbidden digits for the compatible
rows at $h$. Calling the base survivors $B$, the exact uncovered
fraction for the selected progression union is

$$
\frac1M\sum_{r\in B}\prod_h \left(1-\frac{k_h(r)}h\right).
\tag{2}
$$

The program groups rows of the same digit by a Boolean union so an
overlap is counted only once. For each $h$, the digit counts depend
only on $r$ modulo the lcm of the corresponding $g$'s, a divisor of
$M$. This permits a repeated small array or updates of its sparse
columns. A group consisting of just one row contributes $1-1/h$
on one class modulo $g$ and 1 elsewhere. Singleton groups with the
same affected class can be multiplied together first.

We round the surviving weights **upwards** using $S=10^9$. Start
each surviving residue at $w=S$. Multiplication by $1-k/h$ becomes
$w\leftarrow w-\lfloor wk/h\rfloor$. Similarly, if an upper bound
$z/S$ is precomputed for a product of singleton factors, apply
$w\leftarrow w-\lfloor w(S-z)/S\rfloor$. All operands are nonnegative;
$w,z\le S$, the checked digit counts and denominators are at most $S$,
and $S^2<2^{64}$. Sums are within this bound or use Python integers.
No floating-point operation is needed. Subtracting the resulting
upper bound for (2) from 1 gives a covered density of at least

$$
\frac{543094240435245}{720720000000000}>0.7535.
$$

This establishes the lower natural density bound for composites by
containment. A positive uncovered fraction for a selected list would
**not** imply positive density of prime indices.

### Runs with many distinct factors

Start with any block $N_T,\ldots,N_{T+L-1}$. Let $P$ be a positive
period for $10^{83338}$ modulo
$D\prod_{j=0}^{L-1}N_{T+j}^2$. This exists since each $N_t$ and $D$
are coprime to 10. For every $i\ge1$ and $0\le j<L$,

$$
N_{T+iP+j}\equiv N_{T+j}\pmod {N_{T+j}^2}.
$$

Here one divides a numerator congruence by $D$; no cancellation
modulo a possibly non-unit denominator is used. The new number is a
strictly larger multiple of the old, with quotient $1\bmod N_{T+j}$.
So at least one additional distinct prime divides each new number.
Iterate, taking $i=1$ for intermediate steps and keeping all $i\ge1$
in the last step. This proves statement 3, including its positive-density
progression claim. It does not state how often typical blocks occur.

For a simple size bound in the composite case alone, take $T=0$ and
one step; the modulus can even be reduced to $D\prod_{j<L}N_j$.
We may choose $P\le D\prod_{j<L} N_j$. Consequently

$$
\log_{10}P\le\log_{10}D+12460L+41669L(L-1).
$$

Thus among the first $X$ indices there are runs of composite terms of
length at least a positive constant times $\sqrt{\log X}$ for all
sufficiently large $X$ (choose $L$ slightly below the inverse of this
quadratic bound so that $P+L\le X$).

## 2. A conditional density-one statement

**Additional assumptions in this section only:** GRH as specified in
§1.1 of Järviniemi–Teräväinen, and their **Hypothesis 1.2** (an averaged
Brun–Titchmarsh-type estimate). We are not using GRH alone. See
[Järviniemi and Teräväinen, *Composite values of shifted exponentials*,
arXiv:2010.01789v2](https://arxiv.org/pdf/2010.01789v2), especially
Theorem 1.6, §5 equations (5.1)–(5.2) and §9;
[Adv. Math. 429, 109187 (2023)](https://doi.org/10.1016/j.aim.2023.109187).

Under those assumptions, for some $c>0$,

$$
\omega(N_t)\ge c\log\log t
\quad\text{for a natural-density-one set of indices }t,
\tag{3}
$$

where $\omega$ counts distinct prime factors. In particular, the set
of prime indices has density zero. **Zero density is not emptiness.**

Here the coefficient of the exponential matters. Their theorem concerns
$a^n-b$, whereas we need $3573\cdot10^n+1$, not $10^n+3573$.
We transfer the **moment calculation**, not just the conclusion.

Use $a=10$, $b=-3573$, which are coprime, $|b|>1$, and let $X$ be a
large integer. For the set of primes $\mathcal S$ in §4 of the cited
paper with $p\le\sqrt X$, write $m_p=\operatorname{ord}_p(a)$ and
let $\ell_p$ be the least positive solution of $a^{\ell_p}\equiv b$
modulo $p$. Omit primes dividing $ab$ if necessary; bounded exceptions
do not change the asymptotics. On the uniform interval of integers
$1\le n\le X$, put

$$
Z(n)=\sum_p {\bf1}_{n\equiv\ell_p\bmod m_p,\,n\ne\ell_p},
\qquad
W(n)=\sum_p {\bf1}_{n\equiv-\ell_p\bmod m_p}.
$$

The cited moment estimates give
$\mathbb E Z=\mu\sim c_0\log\log X$, $c_0>0$, and
$\mathbb E Z^2=(1+o(1))\mu^2$. Simultaneously negating two residues
preserves compatibility of their congruences and the common period
when compatible. Counts of two residue classes of the same modulus
in $[1,X]$ differ by at most one. The omissions in $Z$ remove at
most one point for a single congruence or two for a pair. Thus the
first moments differ by $O(\sqrt X/X)$ and the second by
$O((\sqrt X)^2/X)=O(1)$, summing even over ordered pairs including
the diagonal. Since $\mu\to\infty$, Chebyshev gives
$W(n)\ge\mu/2$ except at $o(X)$ values of $n$.

Each counted prime has $10^n\equiv(-3573)^{-1}\pmod p$, hence divides
$3573\cdot10^n+1$. The exceptional set remains of relative density zero
on the **fixed** progression $n=12461+83338t$, since it has positive
density among the integers. Dividing by the fixed integer $D$ loses
at most $\omega(D)$ counted primes. This proves (3).

Neither this reflection argument nor the finite cover proves H1,
its negation, or the existence or nonexistence of an A067599 fixed point.
