# A two-direction count for prime/exponent fixed points

Fix an integer $b\ge2$. If $n=\prod p_i^{a_i}\ge2$ with primes
strictly increasing, let $E_b(n)$ be the integer whose digits
concatenate the ordinary base-$b$ expressions of $p_1,a_1,p_2,a_2,\ldots$,
including **every** exponent one. Put
$F_b(X)=\#\{2\le n\le X:E_b(n)=n\}$.

**Theorem.** Without restriction on the number of distinct factors,

$$
                    F_b(X)\ll_b \sqrt X\log X .                 \tag{1}
$$

The implicit constant may depend on the fixed base. This is an
elementary improvement of the logarithm in the
[one-direction argument](../square-root-count/proof.md).
In particular no prime number theorem is needed. The main change
is to **reverse which side of the crossing prime is fixed** when
the remaining exponents are one. The lengths after that prime
are then confined to a narrow band. We include all details,
including the cases where inversion is not available.

## 1. Notation and elementary estimates

Use $\ell(r)$ for digit length, $w(m)$ for the length of the
whole code $E_b(m)$, $w(1)=E_b(1)=0$. Write $V(r)=b^{\ell(r)}$.
A prime-power block $p^a$ has scale-to-value ratio
$$
 \frac{V(p)V(a)}{p^a}\le b^2\frac{a}{p^{a-1}}\le b^2,
 \quad\text{and if }a\ge2,\quad
 \frac{V(p)V(a)}{p^a}\le\frac{2b^2}p,                        \tag{2}
$$
since $a\le2p^{a-2}$ for $a\ge2$.

Here $\log$ denotes the natural logarithm. We record the elementary
estimates for $x\ge2$
$$
 \sum_{p\le x}\frac{\log p}p\le2\log x,\quad
 \pi(x)\ll x/\log x,\quad
 \prod_{p\le x}(1-1/p)^{-1}\asymp\log x .                    \tag{3}
$$
The first follows using
$\sum_{p\le x}\lfloor x/p\rfloor\log p\le\log(\lfloor x\rfloor!)$
and $\lfloor x/p\rfloor\ge x/(2p)$. For the second, primes in
$(m,2m]$ divide $\binom{2m}{m}\le4^m$. Summing the resulting bound
on their logarithms over powers of two gives
$\sum_{p\le x}\log p\ll x$, then split at $\sqrt x$.
The product in (3) dominates the harmonic sum up to $x$.
For the upper bound replace $1/p$ by $p^{-1-\delta}$,
$\delta=1/\log x$. The logarithm changes by at most
$2\delta\sum_{p\le x}(\log p)/p\le4$; the new product is bounded
by $\sum_{n\ge1}n^{-1-\delta}\le1+1/\delta$.
Taking logarithms, $\sum_{p\le x}1/p=\log\log x+O(1)$ since
$\sum_{p}\sum_{j\ge2} 1/(jp^j)<\infty$.

We also use the following approximation: for any real $\beta$ and
integer $Q\ge1$, there are integers $1\le q\le Q$ and $r$ with
$|q\beta-r|\le1/(Q+1)$. Take a smallest circular gap among the
$Q+1$ fractional parts $j\beta\bmod 1$ for $0\le j\le Q$, allowing
coincidences. If $\beta\ge0$, the resulting $r$ is nonnegative.

## 2. The block crossing the midpoint

For $D$ digits put $Y=b^D$ and $Z=\sqrt Y$. It suffices to count
$O_b(Z D)$ solutions to $Y/b\le n<Y$ for all sufficiently large
$D$. Finitely many smaller strata affect only the implied constant.

Take the **first** block whose right edge reaches or passes $D/2$.
Let its prime and exponent be $p,a$, and let $m,e,w$ denote the
product, code and width of all complete blocks preceding it.
Set $L=\ell(p)$, $P=b^L$, $s=D-w-L$, $G=b^s$. Then
$$
 w<D/2,\qquad w+L+\ell(a)\ge D/2,\qquad P/b\le p<P .
$$
Writing $v=n/(mp)$, the code equality becomes
$$
                 mpv=(eP+p)G+R,\quad 0<R<G .                   \tag{4}
$$
Here $R$ begins with the exponent $a$, followed by all later blocks.
We may assume $p>b$: otherwise the crossing block and all earlier
ones use primes at most $b$ and exponents $\le D\log_2 b$, giving
total width $O_b(\log D)$, impossible for large $D$.

**If $m>Z$**, put $u=n/m<Z$. Now $(u,b)=1$, and the complete
suffix has code $E_b(u)$ of width $D-w$. Thus
$mu\equiv E_b(u)\bmod b^{D-w}$ fixes one class of $m$; the
modulus is known from $u$. Below $Y/u$ this allows at most
$1+b^w/u\le1+Z/u$ possibilities. Summing over all $u<Z$ costs
$O_b(Z D)$. We retain $m\le Z$ henceforth.

## 3. A direct count when $T=G/m\ge P$

Fix $m,L$. For given $p$, (4) confines $v$ to an interval of
length $T/p$, so there are $O_b(T/P)$ possible integers.
By (3) there are $O_b(P/L)$ choices of prime $p$, thus
$O_b(T/L)$ choices in total. At a feasible length
$$
 T\le Z b^{\ell(a)}/m\ll_b ZD/(Lm),
$$
by the crossing condition and $a\log_b p\le D$, including $L=1$.

Group $L$ in dyadic ranges $U\le L<2U$. For each fixed $m$,
$T=b^{D-w-L}/m$ decreases geometrically in $L$; the sum of $T/L$
over feasible lengths in this range is $O_b(ZD/(U^2m))$.
All primes dividing $m$ are below $b^{2U}$, so the sum of $1/m$
over these prefixes is $O_b(U)$ by (3). Summing $O_b(ZD/U)$
over dyadic $U$ proves the required bound in this case.

## 4. Forward approximation for a short prime or a repeated suffix

Assume $T<P$, $m\le Z$. Put
$$
       H_0=\sqrt{PT}=Z/\sqrt{mb^w}\ge1 .
$$
Fix $m,L$ and use §1 with $\beta=T$, $Q=\lfloor\sqrt{P/T}\rfloor$.
For such $q,r$ the integer
$$
 J=p(qv-r)=qePT+(qT-r)p+qR/m
$$
is within $P/(Q+1)+QT\le2H_0$ of $qePT$. It is positive:
if $m=1$, $T=G$ is integral, $r=qT$ and (4) gives $p(v-T)=R>0$.
Otherwise $w\ge2$ and
$T/v=pG/n<b^{1-w}\le1/2$, hence $r\le qT+1/2<qv$.
In particular one must **not** count the divisors of zero even
if the interval contains zero.

There are $O(H_0)$ integers to test, and $J\le qpv\le b^{2D}$
since $q\le\sqrt{P/T}\le b^D$. Each $J$ has at most $O_b(D/L)$
distinct prime divisors of length $L$ (use $p\ge b^{L-1}$ for
$L\ge2$). Given $J,p$ the integer $v$ is determined. Thus the
count for $m,L$ is at most
$$
                   \ll_b\frac{D Z}{L\sqrt{mb^w}}.              \tag{5}
$$

**Short prime, $L<2\sqrt D$.** The inequality $T<P$ forces
$m>b^{D-w-2L}\ge b^{D/2-2L}$. For fixed $L$, sum the weight
in (5) over eligible $m$ by multiplying it by
$(m/b^{D/2-2L})^{1/(4L)}\ge1$ and extending to all $m$ supported
on primes at most $b^L$. Since $w$ is additive on coprime products,
$$
 \sum_m\frac1{\sqrt{mb^w}}
 \le b^{-D/(8L)+1/2}
   \prod_{r\le b^L,\ r\ \mathrm{prime}}
   \left(1+\sum_{j\ge1}
      \frac{r^{-j(1/2-1/(4L))}}{b^{(\ell(r)+\ell(j))/2}}\right)
 \ll_b b^{-D/(8L)}(1+L)^{C_b}.                            \tag{6}
$$
The left sum here is restricted to the eligible prefixes. The
$j=1$ term in each factor is $O_b(1/r)$ since $r^{1/(4L)}\le b^{1/4}$.
The rest is also $O(1/r)$ using $b^{\ell(r)}\ge r$ and
$1/2-1/(4L)\ge1/4$. Apply (3) to logarithms of the factors.
The constant $C_b$ is fixed, so the exponential in $\sqrt D$
dominates all powers of $D$ in this range, proving the required
bound upon summing (5).

**Long prime, $L\ge2\sqrt D$, but a repetition at or after $p$.**
There are at most $D/L$ blocks starting with the crossing block.
The scale-to-value ratio of their product is
$b^{D-w}m/n>m/b^w$. By (2) and the repetition,
$$
 m/b^w< 2 b^{2D/L}/p\le2 b^{1-L/2}.
$$
Therefore $1/\sqrt{m b^w}=\sqrt{m/b^w}/m\ll_b b^{-L/4}/m$.
The total of $1/m$ over possible prefixes is $O_b(L)$ by (3).
Again (5) summed over the lengths costs $O_b(ZD)$.

## 5. Reverse approximation for the singleton tail

We now have $m\le Z$ and **all** exponents from the crossing
prime on equal to one. We can discard the other restrictions of
§4 for an upper bound. Write $u=v$ for the product of the primes
strictly after $p$; $u=1$ is allowed. Now reverse the count:
**fix $u,L$**, rather than $m,L$. In particular the following
data are known:
$$
 \begin{aligned}
 s&=1+w(u),& G&=b^s,& R&=b^{w(u)}+E_b(u),\\
 D/2-L&<s\le D/2+1,&(u,b)&=1,&(R,b)&=1.
 \end{aligned}
$$
Indeed the one-digit exponent of $p$ starts the tail; its final
digit is also one. All factors of $u$ are larger than $p>b$.
For this case set
$$
                 H=Z/\sqrt{uG}.
$$
The useful scale bounds are
$$
                       1\le H\le P.                           \tag{7}
$$
If $u>1$ there is at least one later prime, so $u<G/b^2$
(the scale includes two or more one-digit exponents).
Since $G\le bZ$, $uG<Y$. Also $Z/u<bP$ by $Y/b\le mpu$,
$m\le Z$, $p<P$, giving $H=(Z/u)\sqrt{u/G}<P$.
For the empty tail $u=1$, $G=b$, so $H=b^{(D-1)/2}$.
Here $D-w-L=1$ and $w<D/2$ imply $L\ge(D-1)/2$ by integrality.

In (4) reduce modulo $M=PG$. Invert $u$ modulo $M$ to get
$$
 mp\equiv \theta p+\phi\pmod M,\qquad
 \theta\equiv G u^{-1},\quad \phi\equiv R u^{-1}\pmod M.
$$
Thus $\phi$ is a unit. Choose
$Q=\lfloor P/H\rfloor\ge1$. By §1 applied to a representative
$\theta/M$, there are $1\le q\le Q$ and an integer $r$ with
$$
              r\equiv q\theta\bmod M,\qquad |r|\le M/(Q+1).
$$
This choice depends on $u,L,D$, not on $m,p$.
The integer
$$
                  N=p(qm-r)\equiv q\phi\pmod M
$$
can have either sign but is **nonzero**:
$q\le Q\le P<M$ by (7) and $G\ge b$, while $\phi$ is a unit.
Moreover
$$
 \frac{|N|}{M}\le\frac{qY}{uPG}+\frac{P}{Q+1}
       \le\frac{QH^2}P+\frac{P}{Q+1}\le2H ,
$$
by (7). This bounds the number of possible integers
$N$ in the specified class by $O_b(1+H)=O_b(H)$, regardless
of the sign of $r$. For each such $N$, the prime $p$ of length
$L$ must divide $|N|$. Since $M\le Y$ and $H\le Z$, there are
$O_b(D/L)$ such primes. Each determines $m=(N/p+r)/q$ uniquely.
For fixed $u,L$ this gives
$$
              \ll_b \frac{D Z}{L\sqrt{uG}} .                   \tag{8}
$$

## 6. Summing the narrow weight band

The advantage of (8) is a **lower** bound on all tail prime
lengths together with a narrow range for the **sum** of lengths.
Set $c=1/\sqrt b<1$. For each prime $r$ put
$$
  d_r=\ell(r)+1,\qquad
  \lambda(r)=\frac1{\sqrt{r b^{d_r}}}\le\frac c r ,
$$
and extend $\lambda$ multiplicatively to squarefree integers,
with $\lambda(1)=1$. Then $1/\sqrt{uG}=c\lambda(u)$.
The permitted primes of $u$ have $L\le\ell(r)\le D$. By (3)
their unrestricted squarefree product satisfies
$$
 \prod_{L\le\ell(r)\le D}(1+\lambda(r))
 \ll_b (D/L)^c,                                                \tag{9}
$$
using $\sum_{L\le\ell(r)\le D}1/r\le\log(D/L)+O_b(1)$.
For $L\ge2$ this follows by subtracting the prime harmonic sums
up to $b^D$ and below $b^{L-1}$, with $L/(L-1)\le2$; the case
$L=1$ uses the upper estimate alone.

Let $S_L$ sum $\lambda(u)$ over these squarefree products restricted
by $D/2-L<1+w(u)\le D/2+1$. We claim
$$
                     S_L\ll_b (L/D)(D/L)^c .                  \tag{10}
$$
For $L\ge D/8$ this follows directly from (9).
Otherwise $w(u)=\sum_{r\mid u} d_r\ge D/4$ for large $D$.
In $S_L$, multiply each term by at least one in the form
$4w(u)/D$ and expand. Remove one prime $r$ from $u$, leaving $v$.
For each fixed $v$, the possible $d_r$ lie in the interval
$$
 D/2-L-1-w(v)<d_r\le D/2-w(v),
$$
of length $L+1$. For each digit length $j$,
$\sum_{\ell(r)=j}d_r\lambda(r)\ll_b1$, since $\lambda(r)\le c/r$
and (3) gives $O_b(b^j/j)$ primes of that length.
Thus the inner sum over the removed prime costs $O_b(L)$,
even ignoring $r\nmid v$. Sum $\lambda(v)$ unrestrictedly
using (9) to get (10).

Finally sum (8), first over possible $u$ and then over $L$.
By (10) this costs
$$
 \ll_b Z\sum_{L=1}^D (D/L)^c\ll_b ZD ,
$$
where $c<1$ is crucial. This completes the count in a single
digit stratum. Summing geometrically for
$D\le1+\lfloor\log_b X\rfloor$ proves (1). $\square$

## Scope

This is a proof draft with no external review, formal verification
or priority claim. It does not decide whether there is a base ten
fixed point. Nor does it settle convergence of the sum of inverse
square roots over **all** solutions; the
[restricted result](../fixed-factor-count/proof.md) with at most
five distinct primes is separate.
