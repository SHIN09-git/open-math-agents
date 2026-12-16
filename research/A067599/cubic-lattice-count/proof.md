# A cubic lattice and the inverse-square-root endpoint

Let $b\ge2$ be a fixed integer. For $n=\prod p_i^{a_i}\ge2$ with
strictly increasing primes, write $E_b(n)$ for the number formed by
concatenating the ordinary base-$b$ expressions of
$p_1,a_1,p_2,a_2,\ldots$, **including every exponent one**.
For positive integers $k$ put
$$
 F_{b,\le k}(X)=\#\{2\le n\le X:E_b(n)=n,\ \omega(n)\le k\}
$$
where $\omega$ counts distinct prime factors. The decimal case
is [OEIS A067599](https://oeis.org/A067599).

**Theorem.** For every $\epsilon>0$,
$$
 \begin{aligned}
 F_{b,\le 6}(X)&\ll_{b,\epsilon} X^{22/45+\epsilon},\\
 F_{b,\le 7}(X)&\ll_b \frac{\sqrt X}{(\log X)^3}.
 \end{aligned}                                                 \tag{1}
$$
Consequently
$$
 \sum_{\substack{n>X,\ E_b(n)=n\\ \omega(n)\le7}}\frac1{\sqrt n}
 \ll_b \frac1{(\log X)^2}\qquad(X\ge3)
$$
by summing over dyadic intervals. This extends the [restricted
endpoint](../fixed-factor-count/proof.md) from five to seven
distinct factors. No conjecture on primes is assumed. The input
beyond elementary bounds is a **uniform bound for integral points
on plane curves**, not a finite computation.

## 1. Head and widths

Work in one digit stratum $Y/b\le n<Y$, $Y=b^D$. Write $\ell(a)$
for base-$b$ digit length and $W(a)=b^{\ell(a)}$. Each block has
scale-to-value ratio
$$
 \frac{W(p)W(a)}{p^a}\le b^2\frac a{p^{a-1}}\le b^2 .
$$
The product of the ratios is $Y/n>1$, so $p^{a-1}<a b^{14}$
when $\omega(n)\le7$. Thus if $a\ge2$, both $a$ and $p$ are
bounded in terms of $b$ (first use $2^{a-1}/a\to\infty$).
Some exponent must be at least two: appending a singleton block
to a code $e$ produces $b(eW(p)+p)+1>b(e+1)p$, starting with
$e=0$.

The head up to and including the last repeated block has only
finitely many possibilities depending on $b$, since every earlier
prime is smaller. Fix one such head with product $m_0$, code $e_0$,
width $w_0$. Let $t\le6$ be the number of singleton primes after it.
If $t>0$, then $n\equiv1\bmod b$, so $(n,b)=1$.

For $t=0$ there is nothing to count beyond the fixed head.
If $t=1$ then $(m_0-b)p=e_0 b^{D-w_0}+1>0$, so there is at most
one possibility in a stratum. If $t=2$ the primes $q,r$ at fixed
widths satisfy
$$
 m_0 qr=B q+b r+E,\quad
 B=b^2W(r),\quad E=e_0 b^2 W(q)W(r)+b W(r)+1.
$$
Thus $(m_0q-b)(m_0r-B)=m_0 E+bB>0$, both factors positive.
The number is $O_{b,\eta}(Y^\eta)$ for any $\eta>0$ by the divisor
bound; there are at most $D$ width pairs. We use throughout
$\tau(T)\ll_\delta T^\delta$ for every $\delta>0$: in
$\prod_{p^j\parallel T}(j+1)$ one has $j+1\le2^j\le p^{\delta j}$
for all large primes, with a bounded additional factor per
remaining prime.

## 2. Three free primes

For $t\ge3$ fix the widths and also the first $t-3$ singleton
primes. Denote the whole prefix so fixed by product $m$ and code
$e$, and the last three primes by $x,y,z$ of scales $P,Q,R$
respectively. They satisfy
$$
 \begin{aligned}
 mxyz &= A x+B y+C z+E,\\
 A&=b^3 Q R,\qquad B=b^2 R,\qquad C=b,\\
 E&=e b^3 P Q R+b^2 Q R+b R+1.                               \tag{2}
 \end{aligned}
$$
In particular $Y/b\le E<Y$ because the prefix is nonempty,
and every coefficient of a variable is a power of $b$.

**Local bound.** Put $V=1+Y/m^2$. The number of solutions in
these widths is
$$
                   \ll_{b,\eta} V^{4/9+\eta}                 \tag{3}
$$
for every $\eta>0$. We can even count positive integers in the
widths satisfying (2) and $mxyz<Y$; $m$ is coprime to $b$.

### 2.1. Lattice box, including thin directions

Assume at least one solution. Hence $PQR\le b^3Y/m$. Take
differences from one fixed solution and divide coordinates by
$P,Q,R$ respectively. The resulting vectors have norm at most
$\sqrt3$ and belong to the full-rank lattice
$$
 \Lambda=\{(i/P,j/Q,k/R):i,j,k\in\mathbb Z,\
                  A i+B j+C k\equiv0\bmod m\}.
$$
The cube $[-1/4,1/4]^3$ contains $\ll_b V$ lattice vectors.
Indeed their linear forms are multiples of $m$ of absolute value
$O_b(PQR)$, with **no repetitions**. For equal forms subtract
and divide by $C$: reduction modulo $B/C=bR$ kills the difference
in the third coordinate numerator since its absolute value is
at most $R/2$. Next use $A/B=bQ$ for the second, then the first
difference is zero.

Here are details of a useful elementary box reduction. In dimension
three choose a shortest nonzero lattice vector $v_1$, then a
shortest nonzero vector of the lattice projected orthogonally
off $v_1$, then a shortest nonzero vector of the next projection.
These are lattices: each shortest vector is primitive and can
be completed to an integer basis by the Euclidean algorithm in
basis coordinates. Lift the projected vectors to a lattice basis
$v_1,v_2,v_3$ and reduce earlier Gram-Schmidt coefficients to
absolute value $\le1/2$ by subtracting integer multiples of earlier
vectors, working backwards for each lift. If the orthogonal lengths
are $\delta_i$, then
$\delta_{i+1}^2+\delta_i^2/4\ge\delta_i^2$ for $i=1,2$, by
comparison with the shortest vector at step $i$. Thus
$|v_i|\ll\delta_i$, and back substitution from the last orthogonal
direction gives $|n_i|\ll1/\delta_i$ whenever
$|\sum n_i v_i|\le\sqrt3$.

Take $H_i=\max(1,C_0/\delta_i)$ for a sufficiently large absolute
$C_0$ and reorder so that $H_1\ge H_2\ge H_3$. For sufficiently
small absolute $c_0>0$ all sums with $|n_i|\le c_0/\delta_i$
lie in the small cube. There are $\gg H_1H_2H_3$ such sums,
including when some directions contribute only zero. Therefore
$$
             H_1 H_2 H_3\ll_b V .                             \tag{4}
$$
Undoing the three coordinate scalings gives an invertible affine
map from the parameters $n_1,n_2,n_3$ to $x,y,z$, with integer
coefficients. It suffices to count integer parameters in
$|n_i|\le H_i$ satisfying (2) and the original restrictions.

### 2.2. Slices fixing a physical coordinate

Slice by fixing $n_3$. If a physical coordinate is constant on
each whole slice plane, relabel it $x$ and relabel the other
variables, coefficients and scales accordingly. On a slice
containing solutions put $d=mx$, $E'=E+Ax$. Then
$$
 (dy-C)(dz-B)=T=dE'+BC,\qquad (dy-C)z=E'+By .
$$
Both factors on the left are positive. In particular $dy-C$
is a divisor of $T$ in $[Y/(bR),bY/R]$, in a single invertible
class $-C\bmod d$ (as $mxyz\equiv1\bmod b$). It determines the
whole solution. Also $T\le(1+b)dY$: use $By,Cz\le Y$ and
$yz\ge Y/(bd)$. Always $d\le Y$. For $m\le Y^{2/5}$ we have
$V\ge Y^{1/5}$, so $\tau(T)\ll_{b,\eta} V^\eta$.

For $m>Y^{2/5}$ instead $T\ll_b d^{7/2}$ and the number in this
class and interval is $O_b(1)$. For clarity, if $a_i,a_j$ are
distinct such divisors, $g=(a_i,a_j)$ divides
$|a_i-a_j|/d$ since $(g,d)=1$. The fixed ratio of the endpoints
gives $a_i a_j/g^2\gg_b d^2\gg_b T^{4/7}$, hence
$a_i a_j/g^2\ge T^{1/2+1/28}$ for large $T$. Use vectors indexed
by the prime powers $p^j\mid T$, $j\ge1$, whose entries are
$+\sqrt{\log p}$ if $p^j\mid a_i$ and $-\sqrt{\log p}$ otherwise.
Their squared norm is $\log T$ and distinct inner products are
$\log T-2\log(a_i a_j/g^2)\le-(\log T)/14$. The squared norm of
their sum is nonnegative, bounding their number by $15$ for
large $T$. This is the supercritical divisor-packing argument of
[Lenstra, §§2–3](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984b/art.pdf);
bounded $T$ is harmless. The total over slices is therefore
$\ll_{b,\eta}H_3 V^\eta\ll_{b,\eta}V^{1/3+\eta}$.

### 2.3. Genuine cubic slices

Otherwise the leading cubic on each plane is the product of
three nonzero linear forms times $m$, so each slice is a plane
cubic. For an absolutely irreducible plane curve of degree
$j=2,3$ in a square of side $H\ge2$ we use
[J. Pila, *Density of integer points on plane algebraic curves*,
p. 1, Theorem](https://people.maths.ox.ac.uk/pila/alcurves.pdf#page=1):
the count is $O_{j,\eta}(H^{1/j+\eta})$, **uniform** in the
curve and the square. The absolutely irreducible cubic slices
therefore contribute
$$
 \ll_\eta H_3 H_1^{1/3+\eta}\ll_{b,\eta} V^{4/9+\eta},
$$
since $H_3^9 H_1^3\le(H_1H_2H_3)^4$ by the ordering.

A reducible plane cubic over $\mathbb C$ contains an affine line.
The surface (2) contains at most **nine** complex affine lines:
a line must have at least one coordinate constant by its cubic
coefficient. If this constant is zero the remaining linear
relation specifies one line. Otherwise the quadratic coefficient
forces a second constant coordinate; for $z$ varying, say,
$mxy=C$ and $Ax+By+E=0$, at most two choices. Permuting the
variables proves the claim. No such line contains a point with
all three coordinates positive. The parallel slice planes are
disjoint, so at most nine slices are exceptional.

After omitting their lines, the only possible components are
absolutely irreducible conics (at most one per slice, hence
defined over the reals by conjugation). Each costs
$\ll_\eta\min(H_1^{1/2+\eta},H_2)$ by Pila and, alternatively,
by fixing $n_2$ and using degree two. This is
$\ll_{b,\eta} V^{1/3+\eta}$, since
$\min(H_1^{1/2},H_2)^3\le H_1 H_2$. This completes (3).

## 3. Width summation

Let $1\le l_1\le\cdots\le l_t$ denote the singleton lengths,
$S=\sum l_i=D-w_0-t$, $r=t-3$,
$s=\sum_{i\le r}l_i$, $h=S-2s$. Since $3\le t\le6$,
$$
             h\ge(6-t)S/t\ge0.
$$
With the head fixed, $m\asymp_b b^s$ and $V\ll_b b^h$.
The number of choices of the first $r$ primes is
$\ll_b b^s/\prod_{i\le r}l_i$ by the elementary Chebyshev bound
$\pi(u)\ll u/\log u$. Indeed primes in $(j,2j]$ divide
$\binom{2j}j\le4^j$; summing over powers of two and separating
primes below $\sqrt u$ gives this bound. Empty products are one.
Applying (3) gives a total per vector of lengths of at most
$$
 \ll_{b,\eta}
 b^{S/2}\frac{b^{-(1/18-\eta)h}}{\prod_{i\le r}l_i}.
                                                               \tag{5}
$$

For $t\le5$ we have $h\ge S/5$. The number of vectors is polynomial
in $D$, so taking $\eta$ small relative to $\epsilon$ absorbs
this factor and gives $O_{b,\epsilon}(Y^{22/45+\epsilon})$,
since $1/2-1/90=22/45$.

For $t=6$,
$$
 h=(l_6-l_1)+(l_5-l_2)+(l_4-l_3)\ge l_6-l_1.
$$
All six lengths lie within $h$ of $S/6$. At fixed $h$ there are
at most $(2h+2)^6$ vectors. If $h\le S/12$ the denominator in
(5) is at least $(S/12)^3$; otherwise exponential decay absorbs
even that factor. Summing in $h$ with, say, $\eta=1/36$ gives
$O_b(b^{S/2}/S^3)$ (any bounded $S$ is harmless).

Finally sum over the finitely many heads, $t$, and digit strata
up to $1+\lfloor\log_b X\rfloor$. A geometric sum with a
fixed logarithmic factor is dominated by its last term, proving
(1). $\square$

## Scope

The accompanying arithmetic tests check identities and finite
examples, not this analytic proof. No claim of priority, formal
verification or external review is made. This does not show
whether a decimal fixed point exists, or whether the endpoint
series converges with **unrestricted** numbers of prime factors.
