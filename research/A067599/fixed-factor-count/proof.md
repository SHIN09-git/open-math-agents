# Counting fixed points with few distinct primes

For a fixed integer base $b\ge2$, let $E_b(n)$ concatenate the
ordinary base-$b$ expansions of $p_1,a_1,\ldots,p_k,a_k$ when
$n=\prod p_i^{a_i}\ge2$ and $p_1<\cdots<p_k$ are prime. Include
**every exponent**, also one. Put

$$
 F_{b,k}(X)=\#\{2\le n\le X:E_b(n)=n,\ \omega(n)=k\}.
$$

Here $\omega(n)$ counts distinct primes. The base ten problem is
[OEIS A067599](https://oeis.org/A067599).

**Theorem.** As $X\to\infty$, unconditionally,

$$
 \begin{aligned}
 F_{b,1}(X)&\ll_b 1,& F_{b,2}(X)&\ll_b\log X,\\
 F_{b,3}(X)&\ll_{b,\epsilon} X^\epsilon\quad(\epsilon>0),&
 F_{b,4}(X)&\ll_b X^{1/3}/\log X,\\
 F_{b,5}(X)&\ll_b X^{1/2}/(\log X)^2.
 \end{aligned}
$$

Thus even **at the square-root endpoint**

$$
 \sum_{\substack{n\ge2,\ E_b(n)=n\\ \omega(n)\le5}}\frac1{\sqrt n}
   <\infty .
$$

Indeed the tail above $X\ge3$ is $O_b(1/\log X)$ by dyadic summation.
This is not asserted here for arbitrarily many distinct factors.
The proof also gives $F_{b,k}(X)\ll_{b,k}
X^{1-2/(k-1)}/(\log X)^{k-3}$ for fixed $k\ge5$; for $k\ge6$
this is weaker than the [general bound](../square-root-count/proof.md).
All logarithms are natural. No constants are claimed uniform as
$b$ or $k$ varies.

## 1. Finite head, singleton tail

Work in one digit stratum $Y/b\le n<Y$, $Y=b^D$. Write $\ell(v)$
for the length of a positive integer and $V(v)=b^{\ell(v)}$. For
a block $p,a$ the scale-to-value ratio satisfies

$$
 \frac{V(p)V(a)}{p^a}\le b^2\frac{a}{p^{a-1}}\le b^2.
$$

The product of these ratios for a fixed point is $Y/n>1$.
Consequently $p^{a-1}<a b^{2k}$. For $a\ge2$ this bounds $a$
and then $p$ in terms of $b,k$ alone (use $2^{a-1}/a\to\infty$).
Such a repeated block must occur: appending a singleton prime
to a code $e$ produces $(eV(p)+p)b+1>b(e+1)p$, so a string of
only singleton blocks starting at $e=0$ grows too fast.

The prefix through the **last** repeated block therefore belongs to
a finite list depending only on $b,k$, since earlier primes are smaller.
Fix this head with product $m_0$, code $e_0$ and code length $w_0$.
There remain $t\le k-1$ increasing singleton primes.
If $t=0$ there are only finitely many possibilities in all strata.
For $t=1$ we need $(m_0-b)p=e_0 b^{D-w_0}+1>0$, at most one
solution per stratum. If $t\ge1$ then $n\equiv1\bmod b$, so every
prefix product is coprime to $b$.

For $t\ge2$, call the final two primes $q<r$ of lengths $L\le M$,
and write $m,e,w$ for the product, code and code length of the
prefix before $q$. Necessarily $w+L+M+2=D$ and

$$
 \begin{aligned}
 m q r&=C+Bq+br,\\
 B&=b^{M+2},\qquad C=e b^{L+M+2}+b^{M+1}+1,\\
 (m q-b)(m r-B)&=N,\qquad N=mC+bB. \tag{1}
 \end{aligned}
$$

Here $Y/b\le C<Y$ by its digits, hence $mY/b\le N\ll_b mY$.
Both factors are positive, by moving the $br$ or $Bq$ term to
the left in the first line. Each possible $d=m q-b$ thus divides
$N$ and determines $q,r$ uniquely. All $d$ lie in the same
unit class $-b\bmod m$ and in

$$
 \left[\frac{m b^L}{b(b+1)}, m b^L\right),
$$

since integer $mq>b$ implies $mq-b\ge mq/(b+1)$.

When $t=2$, $m=m_0$ is fixed. There are $O(D)$ width pairs
and at most $O_\eta(N^\eta)$ divisors for every $\eta>0$:
in $\prod_{\ell^j\parallel N}(j+1)$ use $j+1\le 2^j\le\ell^{j\eta}$
for large primes, and a finite constant per remaining prime.
Taking $\eta<\epsilon$ absorbs the width factor. This settles
the first three cases of the theorem after summing strata.

## 2. Packing divisors, including the critical scale

We use the weighted prime-power idea of
[H. W. Lenstra, Jr., §§2–3](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984b/art.pdf)
(see also [J. Hales, §4.1](https://arxiv.org/pdf/2410.05030#page=11)).
We need a local estimate valid even when $m$ is **not** above
$N^{1/4}$ by a fixed power; we do not invoke a strictly supercritical
bound at equality.

**Lemma 1.** The number of positive divisors of $N>1$ in an interval
$[W,KW)$, $W>0$, $K>1$, in a single invertible residue class
modulo an integer $m\ge1$ is

$$
 \ll_K (1+N^{1/4}/m)
         \left(\frac{\log N}{\log P^+(N)}\right)^2,            \tag{2}
$$

where $P^+$ denotes the largest prime factor. If $m\ge N^{1/4+\gamma}$
for fixed $\gamma>0$, the count is $O_{K,\gamma}(1)$.

*Proof.* Put $\rho=\min(1,m/N^{1/4})$. Partition into at most
$1+\log K/\log(1+\rho)=O_K(1/\rho)$ half-open intervals of
multiplicative length at most $1+\rho$. In one such interval
$[V,(1+\rho)V)$, take distinct admissible $d_i,d_j$ and
$g=(d_i,d_j)$. Since $(g,m)=1$, $g$ divides $|d_i-d_j|/m$;
the latter is strictly less than $\rho V/m$. Therefore

$$
 d_i d_j/g^2>m^2/\rho^2\ge\sqrt N.
$$

For every divisor $d_i$ use a vector $u_i$ indexed by prime powers
$\ell^j\mid N$, $j\ge1$, with coordinate $+\sqrt{\log\ell}$
if $\ell^j\mid d_i$, $-\sqrt{\log\ell}$ otherwise. Write
$A=\log N$ and $G_{ij}=\langle u_i,u_j\rangle$. The diagonal is
$A$ and $G_{ij}=A-2\log(d_i d_j/g^2)<0$ off the diagonal.
With $h$ divisors in this subinterval,

$$
 \sum_{i,j}G_{ij}^2\le A\sum_{i,j}|G_{ij}|
   = A(2hA-\|\sum_i u_i\|^2)\le2hA^2.
$$

The same sum of squares equals
$\sum_{c,c'}(\sum_i u_{i,c}u_{i,c'})^2$. Keeping just the diagonal
coordinate for $P^+(N)$ gives the lower bound
$(h\log P^+(N))^2$. Summing over subintervals proves (2).
In the supercritical case $\rho=1$ and $G_{ij}\le-4\gamma A$
off diagonal, so $0\le\|\sum_i u_i\|^2\le hA-4\gamma h(h-1)A$.
This proves the last assertion. $\square$

## 3. A prime-class bound with an elementary sieve

For later uniformity we include a short proof. If $P\ge2$,
$d\le P^{1/2}$, $\omega(d)\le3$ and $(a,d)=1$, then

$$
 \#\{p\le P:\ p\text{ prime},\ p\equiv a\bmod d\}
     \ll \frac{P}{d\log P}.                                  \tag{3}
$$

This includes $d=1$. Set $Z=(P/d)^{1/8}$, let $\mathcal S$
consist of squarefree $r\le Z$ coprime to $d$, and define
Selberg-type weights

$$
 G=\sum_{r\in\mathcal S}\frac1{\phi(r)},\qquad
 y_l=\frac{\mu(l)}{\phi(l)G},\qquad
 \lambda_r=r\sum_{\substack{l\in\mathcal S\\r\mid l}}\mu(l/r)y_l
 \quad(l,r\in\mathcal S).
$$

Then $\lambda_1=1$, $|\lambda_r|\le r$, and
$\sum_{r\in\mathcal S,\ l\mid r}\lambda_r/r=y_l$ by inversion
on the divisor-closed set. A prime $p>Z$ has
$(\sum_{r\in\mathcal S,\ r\mid p}\lambda_r)^2=1$. Sum this
nonnegative square over **all** positive integers up to $P$ in
the progression. For $r,s\in\mathcal S$ the simultaneous count
of multiples is $P/(d[r,s])+O(1)$, with $[r,s]$ the lcm.
Its main term after summation is

$$
 \frac{P}{d}\sum_{r,s\in\mathcal S}\frac{\lambda_r\lambda_s}{[r,s]}
 =\frac{P}{d}\sum_{l\in\mathcal S}\phi(l)y_l^2
 =\frac{P}{dG},
$$

using $(r,s)=\sum_{l\mid r,s}\phi(l)$. The error is $O(Z^4)$
and we add at most $Z$ small primes. Finally

$$
 G\ge\sum_{\substack{n\le Z\\(n,d)=1}}\frac1n
 \ge\frac{\phi(d)}{d}\sum_{n\le Z}\frac1n\gg\log P .
$$

Indeed for squarefree $r$, the sum of $1/n$ over positive integers
with radical $r$ is $1/\phi(r)$; for the second inequality split
off from each $n$ its part supported on primes dividing $d$,
then sum that part unrestrictedly. Here $\phi(d)/d\ge4/15$
and $\log Z\ge(\log P)/16$. This proves (3).

## 4. Averaging the largest-factor loss

**Lemma 2.** Let $f(x)=A x^2+B x+C$ have integral coefficients,
$C>0$ with every prime divisor of $C$ dividing $b$. Let $\mathcal P$
be *any* set of primes $p\le P$, $P\ge2$, with $f(p)\ge P$ and
$(f(p),b)=1$. Then, with an absolute implied constant,

$$
 \sum_{p\in\mathcal P}
     \left(\frac{\log P}{\log P^+(f(p))}\right)^2
       \ll \frac P{\log P}.                                  \tag{4}
$$

No bounds on the coefficients or condition on the discriminant
are needed.

*Proof.* For $\ell$ prime not dividing $b$, any root of
$f(x)\equiv0\bmod\ell^j$ is a unit. Invert $x$, writing $z=x^{-1}$:
the equation becomes the monic quadratic
$z^2+BC^{-1}z+AC^{-1}\equiv0\bmod\ell^j$. If there is a root $z_0$,
then every root satisfies

$$
 (z-z_0)(z+z_0+BC^{-1})\equiv0\bmod\ell^j.
$$

At least one factor vanishes modulo $\ell^{\lceil j/2\rceil}$.
Thus the original roots occupy at most two unit classes at this
lower modulus. This covers double roots, $\ell=2$, and also a
leading coefficient zero modulo $\ell$ or even identically zero.
Primes dividing $b$ are excluded from the values by hypothesis.

By the Chinese remainder theorem and (3), for $d\le P^{1/2}$
coprime to $b$ with $\omega(d)\le3$,

$$
 \#\{p\in\mathcal P:d\mid f(p)\}
 \ll \frac{P}{\log P}\prod_{\ell^j\parallel d}
                        2\ell^{-\lceil j/2\rceil}.             \tag{5}
$$

Put $R_p=\log P/\log P^+(f(p))$. For $24\le u\le\log P/\log2$
set $H=P^{1/u}\ge2$. Below, sum only over primes $\ell\le H$
not dividing $b$. Put $J_\ell=\lfloor\log P/(6\log\ell)\rfloor$.
Then $P^{1/8}\le\ell^{J_\ell}\le P^{1/6}$. By (5) and a union
bound the number of $p$ for which some $\ell^{J_\ell}\mid f(p)$
is at most

$$
 \ll \frac{P}{\log P}\, P^{1/24-1/16}
       = \frac{P}{\log P}\,P^{-1/48}.
$$

Outside this exception, $R_p\ge u$ implies

$$
 T(p)=\sum_{\ell\le H,\ \ell\nmid b}(\log\ell)
             \sum_{1\le j\le J_\ell}\mathbf1_{\ell^j\mid f(p)}
    =\log f(p)\ge\log P.
$$

In the expansion of $T(p)^3$ each triple of prime powers has lcm
at most $P^{1/2}$ and at most three distinct prime divisors.
Use (5). For a prime occurring $\nu\in\{1,2,3\}$ times, the sum
of the factors in (5) over all exponent choices for that prime
is bounded by

$$
 \sum_{h\ge1}\big(h^\nu-(h-1)^\nu\big)
             2\ell^{-\lceil h/2\rceil}\ll_\nu 1/\ell ,
$$

by grouping by the maximum exponent and summing a geometric series
with polynomial weights. Thus each equality pattern among the
three primes costs $O((P/\log P)(\log H)^3)$:
one uses $\sum_{\ell\le H}(\log\ell)^\nu/\ell\le2(\log H)^\nu$,
from $\sum_{\ell\le H}\lfloor H/\ell\rfloor\log\ell
\le\log(\lfloor H\rfloor!)$ and $\lfloor H/\ell\rfloor\ge H/(2\ell)$.
Consequently

$$
 \#\{p\in\mathcal P:R_p\ge u\}
 \ll \frac P{\log P}\big(u^{-3}+P^{-1/48}\big).
$$

For $R_p<24$ use (3) with $d=1$. For the rest, sum the last
bound times $(2u)^2$ over $u=24\cdot2^i\le\log P/\log2$,
$i\ge0$. The resulting sums are bounded since $\sum 1/u=O(1)$
along the dyadic sequence and $P^{-1/48}\log^2 P=O(1)$.
This proves (4); the **third** moment avoids a borderline logarithm
in averaging the square. $\square$

## 5. Three singleton primes: the critical case

Write the tail as $p,q,r$, with $z=\ell(p)\le L\le M$, $P=b^z$.
Put $J=D-w_0-3=z+L+M$ and $u=J-3z\ge0$. For given $z$ there
are at most $u+1$ possibilities for $L,M$, since
$(L-z)+(M-z)=u$.

Fix these widths. In (1),

$$
 m=m_0p,\qquad e=(e_0 P+p)b+1,\qquad
 N_p=m_0p\big(((e_0P+p)b+1)b^{L+M+2}+b^{M+1}+1\big)+b^{M+3}.
$$

The last expression is a quadratic polynomial in $p$ with
constant term supported on the primes of $b$. For admissible
$p$, $\gcd(N_p,b)=1$ because $C\equiv1\bmod b$ and $(m,b)=1$;
also $N_p\ge P$ by §1. In particular Lemma 2 applies **without**
any issue from exceptional primes of a varying discriminant.

Here $m\asymp_{b,k}P$ since $p\in[P/b,P)$ and the head is fixed.
Also $\log N_p\ll_{b,k}D$ by (1). Apply Lemma 1 with $K=b(b+1)$
to each $p$ and sum using (4), $\log P=z\log b$. This bounds
the number for these widths by

$$
 \ll_{b,k}
 \left(1+Y^{1/4}P^{-3/4}\right)
 \left(\frac D z\right)^2\frac{P}{z}.                       \tag{6}
$$

Now $P\asymp_{b,k}Y^{1/3}b^{-u/3}$ and $D/z\ll_{b,k}1+u$
since $D=3z+u+w_0+3$. Both $P$ and $Y^{1/4}P^{1/4}$ are
$O_{b,k}(Y^{1/3}b^{-u/12})$. Thus (6) is at most

$$
 \ll_{b,k} \frac{Y^{1/3}}D(1+u)^3 b^{-u/12}.
$$

Each $u$ determines at most one $z$. Including the $u+1$
width multiplicity and summing the convergent series gives
$O_{b,k}(Y^{1/3}/D)$.

## 6. Four or more singleton primes

Write $s=t-2\ge2$ and $z_1\le\cdots\le z_s\le L\le M$ for
the singleton lengths, so $J=D-w_0-t=\sum_i z_i+L+M$.

If $m\le Y^{2/5}$ then (1) and (2), using only $P^+(N)\ge2$,
bound the count for each $m,L,M$ by
$O_b((1+Y^{1/4}m^{-3/4})D^2)$. The integer $m$ determines its
own ordered factorization and code. Even summing over **all**
integers up to $Y^{2/5}$ and $D^2$ width pairs gives

$$
 O_b\big((Y^{2/5}+Y^{1/4+1/10})D^4\big)=O_b(Y^{2/5}D^4).
$$

If $m>Y^{2/5}$ then $N\ll_b mY\le m^{7/2}$ up to a base-dependent
constant. For all sufficiently large $D$ this implies
$m\ge N^{1/4+1/100}$ because $2/7>1/4+1/100$.
Now Lemma 1 gives $O_b(1)$ pairs for each $m,L,M$.

Put

$$
 u=t(L+M)-2J=2\sum_{i=1}^s(L-z_i)+s(M-L)\ge0 .
$$

All the gaps on the right are at most $u$, and given $J$ they
determine all the lengths. Hence at most $(1+u)^{s+1}$ width
tuples occur for this $u$. Also $D/z_i\ll_{b,k}1+u$ since the
maximum length is at most $z_i+2u$, and
$\sum z_i=(1-2/t)J-u/t$. By (3) with $d=1$, for each tuple the
number of possible prefixes is

$$
 \ll_{b,k}\prod_{i=1}^s\frac{b^{z_i}}{z_i}
 \ll_{b,k}\frac{Y^{1-2/t}}{D^s}(1+u)^s b^{-u/t}.
$$

Summing in $u$ gives $O_{b,k}(Y^{1-2/t}/D^{t-2})$, absorbing
the small-$m$ part since $1-2/t\ge1/2$. This includes $t=4$
with the square of the logarithm in the denominator.

Finally sum over the finitely many heads, $t\le k-1$, and the
digit strata up to $1+\lfloor\log_b X\rfloor$; the top positive
power dominates each geometric sum with its displayed logarithmic
factor. This proves the theorem. $\square$

## Status

This is a proof draft, not a statement of priority, peer review
or formal verification. No finite enumeration and no conjecture
on primes are inputs. In particular nothing here decides whether
a base ten fixed point exists.
