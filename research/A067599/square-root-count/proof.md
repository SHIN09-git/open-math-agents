# A square-root bound for the number of prime/exponent fixed points

Fix an integer base $b\ge2$. For $n\ge2$ write
$n=\prod_{i=1}^k p_i^{a_i}$ with strictly increasing primes $p_i$.
Let $E_b(n)$ concatenate the ordinary base-$b$ expansions of
$p_1,a_1,\ldots,p_k,a_k$, **including all exponents one**.
For $b=10$ this is [OEIS A067599](https://oeis.org/A067599). Define
$$
 F_b(X)=\#\{2\le n\le X: E_b(n)=n\}.
$$

**Theorem.** For every fixed $b$ and $\epsilon>0$,
$$
 F_b(X)\ll_{b,\epsilon}
   \sqrt X\,(\log X)^{1+\alpha_b+\epsilon},
 \qquad
 \alpha_b=\frac{b-1}{b^2\log b}.                             \tag{1}
$$
Here and throughout $\log$ is natural. In particular
$F_{10}(X)\ll\sqrt X\,(\log X)^{1.04}$ since
$\alpha_{10}=0.09/\log 10<0.04$.
There is also an elementary bound
$$
 F_b(X)\ll_b \sqrt X\,(\log X)^{1+1/\sqrt b},                \tag{2}
$$
proved first. Only the sharpening uses the prime number theorem.
There is no hypothesis on zeros, prime randomness, the number of
distinct factors or the existence of a fixed point.

Unlike the [earlier geometric bound](../global-count/convex.md),
this argument singles out just **one prime**, leaving *its exponent*
inside the unknown suffix. A rational approximation makes an integer
multiple of that prime lie in a short interval. The interval can
contain zero, so the proof that the particular multiple is **positive**
is essential.

## 1. One digit stratum

Write $\ell(a)$ for the number of base-$b$ digits of $a\ge1$. Work with
$n$ of $D$ digits, $b^{D-1}\le n<b^D$, and put $Z=b^{D/2}$.
Choose the first prime/exponent block whose right edge reaches or
passes the midpoint. Write $m$ for the product of all complete blocks
strictly before this block, $e=E_b(m)$ for its code, and $w$ for that
code's width. The empty prefix has $m=1$, $e=w=0$. In particular
$w<D/2$. Let $p$ be the prime in the crossing block and $a$ its exponent.
Write $L=\ell(p)$, $P=b^L$, $G=b^{D-w-L}$. Thus
$$
 w+L+\ell(a)\ge D/2,\qquad
 P/b\le p<P,\qquad p>\text{every prime dividing }m.
$$
Let $v=n/(mp)$, which includes $p^{a-1}$ and all later factors.
The fixed point equation gives
$$
 mpv=(eP+p)G+R,\qquad 0<R<G.                               \tag{3}
$$
Here $R$ begins with the positive exponent $a$, not with the next
prime. For any $m$, the prefix $e,w$ is determined by its ordinary
ordered prime factorization.

### The large-prefix case $m>Z$

Put $u=n/m<Z$. For all sufficiently large $D$, we have
$\gcd(u,b)=1$. Indeed, if a prime dividing $b$ occurs in $u$ then
all primes of $m$ are less than $b$. Every exponent is at most
$D\log_2 b$, so then $w=O_b(\log D)$. The number $k$ of distinct
primes is $o(D)$ uniformly, since $k!\le n<b^D$. A block $r^j$ has
scale-to-product ratio
$$
 \frac{b^{\ell(r)+\ell(j)}}{r^j}
 \le b^2\frac{j}{r^{j-1}}\le b^2.
$$
Applying this to the suffix gives $m<b^{w+2k}=b^{o(D)}$,
a contradiction.

The suffix consists of complete blocks, so for fixed $u$ we know
its code $E_b(u)$ and width $D-w$. Then
$$
 m u\equiv E_b(u)\pmod{b^{D-w}}
$$
fixes one residue class of $m$ modulo $b^{D-w}$. Since $m<b^D/u$,
there are at most $1+b^w/u\le1+Z/u$ choices. Their sum over $u<Z$
is $O_b(ZD)$. Finitely many exceptional small $D$ are absorbed in
the final constant.

Henceforth $m\le Z$. Put
$$
 T=G/m,\qquad H=\sqrt{PT}=\frac{Z}{\sqrt{m b^w}}\ge1.
 \tag{4}
$$
The fact that $H$ is independent of $L$ for fixed $m,D$ is useful.

## 2. The short integer interval when $T<P$

Fix $m,L$. Set $Q=\lfloor\sqrt{P/T}\rfloor\ge1$. There are integers
$1\le q\le Q$ and $r\ge0$ with
$$
 |qT-r|\le 1/(Q+1).
$$
This follows by placing the $Q+1$ fractional parts of $iT$,
$0\le i\le Q$, on a circle and taking a smallest gap, including
the wraparound gap. A coincidence gives zero error. Take one such
pair once and for all for this $m,L$. In particular the choice is
**independent of $p,v,R$**.

Multiplying (3) by $q/m$ and rearranging gives the integer
$$
 N=p(qv-r)= q e P T+(qT-r)p+qR/m.
$$
Consequently
$$
 |N-q ePT|<P/(Q+1)+Q T\le 2H.                             \tag{5}
$$

**Why zero does not occur.** If $m=1$ then $T=G$ is an integer,
$r=qT$ and (3) gives $p(v-T)=R>0$. In the nonempty case $w\ge2$,
and
$$
 \frac{T}{v}=\frac{pG}{n}<\frac{b^{D-w}}{b^{D-1}}
  =b^{1-w}\le\tfrac12 .
$$
Thus $r\le qT+1/2<qv/2+1/2\le qv$. Both cases give $N>0$.
This covers ties in rounding as well as $v=1$. In particular when
$e=0$ the interval is **centered at zero**, but only its positive
integers are used. In fact the empty-prefix case with $T<P$
has no solutions at all, since then $G\le P/b\le p$ by digit
lengths and (3) would give $p\mid R$ with $0<R<G$.

There are $O(H)$ positive integers in (5). Also $N\le qpv\le b^{2D}$:
indeed $q\le\sqrt{P/T}\le b^D$ since $P\le b^D$ and
$T\ge1/m\ge b^{-D/2}$. For each $N$, the possible $p$ are prime
divisors with exactly $L$ digits. There are $O_b(D/L)$ of them:
use $p\ge b^{L-1}$ when $L\ge2$ and $p\ge2$ otherwise.
Given $p,N$, necessarily $v=(N/p+r)/q$, hence $n=mpv$ is determined.
The count for this $m,L$ is therefore
$$
 \ll_b \frac{D}{L}H
 =\frac{DZ}{L\sqrt{m b^w}}.                               \tag{6}
$$
No enumeration of exponents is needed, and we have only used **prime**
divisors, not the maximal order of the general divisor function.

## 3. Two elementary harmonic estimates

Let $P^+(m)$ denote the largest prime factor, $P^+(1)=1$. For
$Y\ge2$,
$$
 \sum_{P^+(m)\le Y}\frac1m
 =\prod_{p\le Y}(1-1/p)^{-1}\ll\log Y,\quad
 \sum_{p\le Y}\frac{\log p}p\le 2\log Y.                  \tag{7}
$$
The second follows from
$\sum_{p\le Y}\lfloor Y/p\rfloor\log p\le\log(\lfloor Y\rfloor!)$
and $\lfloor Y/p\rfloor\ge Y/(2p)$. For the first, compare the
logarithm of the product with that for $p^{-1-1/\log Y}$ instead
of $1/p$. Their difference is at most
$2\sum_{p\le Y}(\log p)/(p\log Y)\le4$. The latter product is
bounded by $\sum_{j\ge1}j^{-1-1/\log Y}\le1+\log Y$.

Also
$$
 \sum_{P^+(m)\le b^L} m^{-1+1/(2L)}\ll_b L.              \tag{8}
$$
In the logarithm of its Euler product the change from (7) costs
$O_b(L^{-1}\sum_{p\le b^L}(\log p)/p)=O_b(1)$:
$p^{1/(2L)}\le\sqrt b$ and $p^{-1+1/(2L)}\le 1/\sqrt2$.
These estimates require no prime number theorem.

## 4. The complementary case $T\ge P$

For a given $p$, (3) confines $v$ to an interval of length $T/p$.
Even summing over all integers $P/b\le p<P$ gives $O_b(T)$ choices
at fixed $m,L$ since $P\le T$. At any feasible length we also have
$$
 T\le Z b^{\ell(a)}/m\ll_b ZD/(L m).                      \tag{9}
$$
Indeed the crossing condition gives the first inequality, and
$a\log_b p\le D$ gives $a\ll_b D/L$, including $L=1$.

Group $L$ into dyadic intervals $U\le L<2U$ with $U=1,2,4,\ldots$.
For each $m$, the sum of $T=b^{D-w-L}/m$ over feasible $L$ in this
interval is at most a constant times its first term, hence by (9)
$\ll_b ZD/(Um)$. All primes of $m$ are below $b^{2U}$.
Equation (7) shows that the entire interval costs $O_b(ZD)$.
There are $O(\log(2D))$ intervals, for a total
$O_b(ZD\log(2D))$. We assign $T=P$ to this direct count. Neither argument assumes
that the midpoint falls in the prime rather than in the exponent.

## 5. Elementary completion of the count

Define $w(m)$ as the width of the whole ordered code of $m$, with
$w(1)=0$. This width is additive over coprime factors. Summing (6)
uses the product
$$
 \sum_{P^+(m)\le b^L}\frac1{\sqrt{m b^{w(m)}}}
 =\prod_{p\le b^L}
 \left(1+\sum_{j\ge1} p^{-j/2} b^{-(\ell(p)+\ell(j))/2}\right)
 \ll_b L^{1/\sqrt b}.
$$
In each local sum the term $j=1$ is at most $b^{-1/2}/p$ and
$j\ge2$ contribute $O_b(p^{-3/2})$ in total. Use (7) and
$\sum_{p\le b^L}1/p\le\log L+O_b(1)$, which follows by taking the
logarithm there. Now sum (6) over $1\le L\le D$:
$$
 \ll_b ZD\sum_{L\le D} L^{-1+1/\sqrt b}
 \ll_b Z D^{1+1/\sqrt b}.
$$
The other cases in §§1 and 4 are absorbed. Summing geometrically
over $D\le1+\log_b X$ proves (2).

## 6. Sharpening the logarithm

The following improvement of §5 gives (1). Continue to assume
$T<P$ and $m\le Z$.

### Prefix product below its digit scale: $m<b^w$

First suppose $L<2\sqrt D$. The inequality $T<P$ forces
$m>b^{D-w-2L}\ge b^{D/2-2L}$. The weight
$1/\sqrt{m b^w}$ is at most $1/m$. By (8), summing these weights
over the possible prefixes costs
$$
 \ll_b L\,b^{-(D/2-2L)/(2L)}
 \ll_b L\, b^{-D/(4L)}.
$$

For $L\ge2\sqrt D$, at least one exponent in the suffix starting
at $p$ must exceed one. Otherwise, appending any prime $r$ with
exponent one to a code $c$ gives
$b(c b^{\ell(r)}+r)+1>b(c+1)r$.
With $t\ge1$ such blocks we would have $m>b^t(e+1)>b^w$
(the empty prefix is not in this case). For a repeated block $r^j$,
its scale-to-product ratio is at most $2b^2/r$ since
$j/r^{j-2}\le2$ for $j\ge2$. There are at most $D/L$ suffix blocks.
As $r\ge p\ge b^{L-1}$, the product of their ratios implies
$$
 \frac{m}{b^w}<\frac{2b^{2D/L}}p\le 2b^{1-L/2}.
$$
Now $1/\sqrt{m b^w}=\sqrt{m/b^w}/m\ll_b b^{-L/4}/m$,
so (7) bounds the weight sum by $O_b(L b^{-L/4})$.
Both ranges together contribute $O_b(ZD)$ in (6).

### Prefix product at least its digit scale: $m\ge b^w$

Fix $0<\theta<1/2$. Then
$$
 \frac1{\sqrt{m b^w}}\le m^{-\theta} b^{-(1-\theta)w}.
$$
The sum of these larger weights over all $P^+(m)\le b^L$ has Euler
factors whose nonconstant terms are
$$
 p^{-\theta} b^{-(1-\theta)(\ell(p)+1)}
       +O_{b,\theta}(p^{-1-\theta}).
$$
Indeed the remaining exponents $j\ge2$ give a geometric majorant
with ratio $p^{-\theta}$. Their total over primes converges.

For clarity, even bounding the first term by $b^{\theta-1}/p$
alone proves a log exponent $1+1/b+\epsilon$ by (7), without using
the prime number theorem. For (1) use instead the classical
[prime number theorem](https://www.renyi.hu/~p_erdos/1949-02.pdf#page=2),
$\pi(x)\sim x/\log x$. Partial summation over a single digit length
$j$ gives
$$
 \sum_{b^{j-1}\le p<b^j} p^{-\theta}
   \sim \frac{b^{j(1-\theta)}}{j\log b}
             \frac{1-b^{\theta-1}}{1-\theta}
 \qquad(j\to\infty).
$$
For example, on $[b^{j-1},b^j]$ one has
$\pi(u)=(1+o(1))u/(j\log b)$ uniformly. Inserting this into the
end terms and integral in partial summation gives the displayed
expression, with endpoint inclusions immaterial asymptotically.

Thus the logarithm of the Euler product is at most
$$
 (\alpha_b(\theta)+o(1))\log L,\qquad
 \alpha_b(\theta)=\frac{b^{\theta-1}(1-b^{\theta-1})}
                           {(1-\theta)\log b}.
$$
A prime equal to $b^L$ can only give a bounded endpoint term.
Choose $\theta$ small but **fixed** so
$\alpha_b(\theta)<\alpha_b+\epsilon/2$. The weight sum is then
$O_{b,\epsilon}(L^{\alpha_b+\epsilon})$. Substitution into (6)
and geometric summation over digit strata prove (1).

## 7. Scope

In particular for every $\sigma>1/2$, the sum of $n^{-\sigma}$ over
fixed points $n>Y$ is
$O_{b,\sigma,\epsilon}(Y^{1/2-\sigma}(\log Y)^{1+\alpha_b+\epsilon})$
by splitting into dyadic intervals. No endpoint assertion at $1/2$
is made. There is no implication that the set is nonempty, finite
or infinite in base ten. No finite enumeration, formal verification
or claim of priority is used in this proof draft.
