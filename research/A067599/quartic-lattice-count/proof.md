# A quartic determinant saving and short-vector averaging

For a prime factorization $n=\prod p_i^{a_i}\ge2$ in strictly
increasing order of the primes, concatenate the ordinary base-$b$
digits of $p_1,a_1,p_2,a_2,\ldots$, **including every exponent
one**, and call the resulting integer $E_b(n)$. Let
$$
 F_{b,\le k}(X)=\#\{2\le n\le X:E_b(n)=n,\ \omega(n)\le k\},
$$
where $\omega$ counts distinct prime factors. The base ten case
is [OEIS A067599](https://oeis.org/A067599).

**Theorem.** For every fixed integer $b\ge2$,
$$
 \begin{aligned}
 F_{b,\le8}(X)&\ll_b X^{1/2-1/1200},\\
 F_{b,\le9}(X)&\ll_{b,\epsilon}
        \frac{\sqrt X}{(\log X)^{4-\epsilon}}\qquad(\epsilon>0).
 \end{aligned}                                                 \tag{1}
$$
In particular, for $0<\epsilon<3$ and $X\ge3$,
$$
 \sum_{\substack{n>X,\ E_b(n)=n\\ \omega(n)\le9}} n^{-1/2}
      \ll_{b,\epsilon}(\log X)^{-3+\epsilon}
$$
by dyadic summation.

This continues the [cubic argument](../cubic-lattice-count/proof.md).
Two main additions matter. The congruence lattice gives **large
primitive top coefficients** after the change of variables,
saving a power in an auxiliary-polynomial bound. Also a very long
side of the reduced box implies a short lattice vector, which
cannot occur for many different prefixes at the same widths.

## 1. Four free slots

Use the head reduction of [the cubic note, §1](../cubic-lattice-count/proof.md),
replacing $14$ by $18$ in the bound on repeated primes. To recall:
in a digit stratum $Y/b\le n<Y$, $Y=b^D$, every block contributes
at most $b^2a/p^{a-1}\le b^2$ to the product $Y/n>1$ of ratios
between digit scales and prime powers. Thus $p^{a-1}<a b^{18}$,
so for $a\ge2$ the exponent and prime are bounded. At least one
repetition is necessary since every singleton appended to code $e$
produces $b(e b^{\ell(p)}+p)+1>b(e+1)p$, where $\ell$ is digit
length. The head up to and including the last repetition therefore
ranges over a finite set depending only on $b$.

Fix a head of product $m_0$, width $w_0$, and the number $t\le8$
of following singleton primes. The cubic note's argument gives
$O_{b,\eta}(Y^{22/45+\eta})$ per stratum for $t\le5$ and
$O_b(\sqrt Y/D^3)$ for $t=6$. For (1) we need **stronger** results
when $t=6$, so we handle $6\le t\le8$ together below.

Fix their widths $1\le l_1\le\cdots\le l_t$, and put
$$
 r=t-4,\quad S=\sum_{i=1}^t l_i=D-w_0-t,\quad
 s=\sum_{i=1}^r l_i,\quad h=S-2s,\qquad M=b^s,\quad V=b^h .
$$
Then $h\ge(8-t)S/t\ge0$ and $Y\asymp_b M^2 V$.
For any given choice of the first $r$ singleton primes the resulting
whole prefix has product $m\asymp_b M$ and some code $e$.
The integer $m$ determines this prefix uniquely by factorization.
We need only $m$ coprime to $b$, since the final digit is one.

Write $x_1,\ldots,x_4$ for the remaining primes and
$P_i=b^{l_{r+i}}$, so $\prod P_i=MV$. On expanding the digits,
$$
 m\prod_{i=1}^4 x_i = E+A\cdot x,\qquad
 A_i=b^{5-i}\prod_{j>i}P_j,\qquad
 E=e b^4\prod P_i+\sum_{i=1}^4 A_i/b .                        \tag{2}
$$
In particular $E>0$, $E\equiv1\bmod b$, and
$A_i/A_{i+1}=b P_{i+1}$. The physical ranges are
$P_i/b\le x_i<P_i$.

We will show that for fixed head and widths, **summing over
the prefixes as well**, there are
$$
                         \ll_b M V^{247/500}                   \tag{3}
$$
solutions. Bounded $V$ is harmless by the lattice bound below.

If $P_1\le V^{7/16}$, fix $x_1$ as well. The local bound (3)
of the [cubic note](../cubic-lattice-count/proof.md) applies
to the remaining three slots with $1+Y/(mx_1)^2\ll_b V/P_1^2$.
That bound uses just a nonempty prefix coprime to $b$, not a
limit on the number of prime factors. Even counting all
$O_b(M)$ possible integers $m$ and all $x_1$, the result is
$$
 \ll_{b,\eta} M P_1(V/P_1^2)^{4/9+\eta}
 \ll_{b,\eta} M V^{71/144+\eta}.
$$
Here $71/144=4/9+7/144<247/500$. Henceforth assume
$$
                 P_1>V^{7/16},\qquad M>V^{3/4},               \tag{4}
$$
the latter following from $\prod P_i=MV$.

## 2. Controlling the primitive quartic

Fix a feasible $m$ and one solution $x^0$. Consider the integer
lattice $\mathcal L=\{v\in\mathbb Z^4:m\mid A\cdot v\}$.
It has index $m$ since every $A_i$ is a unit modulo $m$.
Moreover **each** coordinate projection is all of $\mathbb Z$:
prescribe that coordinate and adjust another modulo $m$.

Divide the coordinates by $P_i$ and apply the box reduction of
[the cubic note, §2.1](../cubic-lattice-count/proof.md) in dimension
four. Explicitly, the scaled small cube $[-1/4,1/4]^4$ has
$O_b(1+\prod P_i/m)=O_b(V)$ lattice vectors, since $A\cdot v$
is a multiple of $m$ of size $O_b(\prod P_i)$ and is injective
on this cube by the successive ratios $A_i/A_{i+1}=bP_{i+1}$.
Take shortest primitive vectors in successive orthogonal projections
and lift to a basis, reducing earlier Gram-Schmidt coefficients
to absolute value $\le1/2$. As before, successive orthogonal
lengths satisfy $\delta_{i+1}\ge\sqrt3\,\delta_i/2$ by shortest
comparison. Each basis vector has scaled norm $O(\delta_i)$;
back substitution bounds its coefficient on any vector of scaled
norm at most two by $O(1/\delta_i)$. The integer coefficient
ranges $|u_i|\le c/\delta_i$ for a small absolute $c$ already fit
in the small cube.

Thus for an integral basis matrix $B$ of $\mathcal L$ (columns
unscaled back to the original coordinates), all solutions satisfy
$$
 x=x^0+B u,\quad u\in\mathbb Z^4,\quad |u_i|\le H_i,\quad
 H_1\ge H_2\ge H_3\ge H_4\ge1,\quad H_1H_2H_3H_4\ll_b V.      \tag{5}
$$
Here we took $H_i=\max(1,C/\delta_i)$ for a large absolute
constant $C$ and reordered columns. In particular there are
$O_b(V)$ possibilities. Also, writing $K=H_1$, if $K>1$ then
some nonzero $v\in\mathcal L$ satisfies $|v_i|\ll P_i/K$.

Let $B_i$ denote row $i$. The transformed equation is $f(u)=0$,
$$
 f(u)=\prod_{i=1}^4(x_i^0+B_i u)
     -(E+A\cdot x^0)/m-ABu/m .
$$
The polynomial is integral by construction, and absolutely
irreducible. Indeed, before the invertible affine substitution,
(2) is linear in $x_4$ with coprime coefficients:
$m x_1 x_2 x_3-A_4$ does not vanish identically on the plane
$E+\sum_{i=1}^3 A_i x_i=0$ (set $x_1=x_2=0$).
Each row $B_i$ is primitive by coordinate surjectivity; Gauss's
lemma makes $f_4=\prod_i (B_i u)$ primitive, and so also $f$.
In the maximum coefficient norm,
$$
                 \|f_4\|\gg\prod_i |B_i|
                      \ge|\det B|=m\gg_b M.                   \tag{6}
$$
For the first inequality normalize each row to Euclidean length
one; the norm of the product has a positive minimum on the compact
product of unit spheres, since the polynomial ring is a domain.
The next inequality is Hadamard's.

Finally **no complex affine line on (2) contains a positive
real point**. Along a line through such a point the degree of the
product equals the number of varying coordinates, hence is at
most one. With only $x_i$ varying, the constant term would require
$E+\sum_{j\ne i} A_j x_j=0$, impossible. This also rules out
higher-dimensional affine linear spaces through the points counted.

## 3. Auxiliary polynomial and surface sections

Write $a=4^{-1/3}$. Apply
[Castryck–Cluckers–Dittmann–Nguyen, Proposition 4.2.1](https://arxiv.org/pdf/1904.13109#page=17)
with dimension $3$, degree $4$, height $2K$. It gives a polynomial
$g$ not divisible by $f$ vanishing on all integral points in the
box on $f=0$, of degree at most
$$
 N\ll 1+\log(2K)+
      K^a\frac{1+\log(2K)+\log\|f_4\|}{\|f_4\|^{a/12}} .
                                                               \tag{7}
$$
We use the first alternative in the minimum there. We may take
$N\ge1$. By (6), $\|f_4\|/M$ is bounded below, and
$\log(2+z)/z^{a/12}$ is bounded for $z$ bounded away from zero.
Thus the last term in (7) is
$O_b(K^a M^{-a/12}\log(2KM))$.

Over $\mathbb C$, the intersection $f=g=0$ is empty or a union
of surfaces of total degree $\le4N$, by the dimension theorem
for hypersurface sections and Bézout. Indeed $f$ is absolutely
irreducible and $g$ is not a multiple even over $\mathbb C$
(by division over $\mathbb Q$). We need only components meeting
the positive physical region. On **each** such surface at least
one of $u_3,u_4$ is nonconstant, as otherwise the surface would
equal an affine plane. Fix that coordinate, in $O(H_3)$ ways.
Each nonempty section consists of curves of total degree at most
the degree of its surface, by the same section and degree bounds. This component-dependent choice avoids the
problem of exceptional sections of dimension two.

Lines contribute nothing by §2. For each integral curve over
$\mathbb C$ of degree $j\ge2$ use
[Binyamini–Cluckers–Novikov, Theorem 2 (27)](https://arxiv.org/pdf/2302.04209#page=7)
to bound the number of integral points by
$$
 O\big(j^2(2K)^{1/j}(\log(2K))^\kappa\big)
$$
for an absolute $\kappa$ (enlarge the height to at least three
if needed). The degree dependence matters. For $j\le\log(2K)$
this is $\ll j K^{1/2}(\log(2K))^{\kappa+1}$; for larger $j$
it is $\ll j^2(\log(2K))^\kappa$. Summing using the stated
degree budgets gives for this prefix
$$
 \ll H_3\big(N K^{1/2}+N^2\big)(\log(2K))^{\kappa+1}.           \tag{8}
$$

## 4. Averaging long sides

For large $V$ and any real $V^{1/4}\le U\le V^{7/16}$,
the number of feasible prefixes with $K\ge U$ is
$$
                 \ll_{b,\eta} M V^{1+\eta}/U^4 .              \tag{9}
$$
Indeed (5) supplies a nonzero $v$ with $|v_i|\ll P_i/U$.
There are $O_b(MV/U^4)$ choices, since every $P_i>V^{7/16}$
by (4). For large $V$ each vector lies in the small scaled cube,
so $0<|A\cdot v|\ll_b M V$ by injectivity. This integer depends
on the **widths and vector only**, not on $m$, and $m$ divides it.

If $h\ge S/16$, then $MV\le b^S\le V^{16}$, so the ordinary
divisor bound gives $O_{b,\eta}(V^\eta)$ choices of $m$ per
vector. If $h<S/16$, then necessarily $t=8$ and
$$
       h=\sum_{i=1}^4(l_{9-i}-l_i)\ge l_8-l_1 .
$$
Thus each width is at least $S/8-h>S/16$. The first four
singleton primes all exceed or equal $b^{S/16-1}$. A nonzero
integer of size $\ll_b b^S$ has only $O_b(1)$ such prime divisors
for large $S$, and the remaining head is fixed. This proves (9)
without an error depending on $M^\eta$ near equal widths.

The prefixes with $K\ge V^{7/16}$ cost
$O_{b,\eta}(M V^{1/4+\eta})$ by (9) and the trivial $O_b(V)$
count per prefix. For the rest put $L=\max(1,K/V^{1/4})$.
From (4) and (7),
$$
 N\ll_b L^a V^{3a/16}\log(2V).
$$
Indeed $K\le V^{1/4}L$ and one can write $M=V^{3/4}z$ with
$z\ge1$ and absorb $z^{-a/12}\log z$; recall $K\ll_b V$.
Using $a<63/100$ gives
$$
 N\ll_b L^{63/100} V^{1182/10000}\log(2V),\qquad
 3(63/100)/16<1182/10000.
$$
Since $H_3\le K$, (8) is at most
$$
 \ll_b L^{226/100} V^{4932/10000}(\log(2V))^{\kappa+3}.           \tag{10}
$$
Here the two exponents of $V$ before taking the maximum are
$3/8+1182/10000$ and $1/4+2364/10000$.

For a dyadic range $L_0\le L<2L_0$ the prefix count is
$\ll_{b,\eta}M V^\eta L_0^{-4}$, by (9) when $L_0>1$, and
trivially otherwise. The dyadic sum converges since $226/100<4$.
Take $\eta$ sufficiently small and absorb the logarithms to
obtain (3), since $4932/10000<247/500$.

## 5. Finishing the width count

For $6\le t\le7$, (3) is $O_b(b^{S/2-3h/500})$ with
$h\ge S/7$. The polynomial number of width vectors is absorbed
since $3/3500>1/1200$.

For $t=8$ and $h>1500\log_b D$, (3) is
$O_b(b^{S/2}D^{-9})$. To sum all such vectors use that for
each $h$ all widths lie within $h$ of $S/8$, as in §4.
Thus there are at most $(2h+2)^8$ vectors per $h$.
The resulting geometric tail is
$O_b(b^{S/2}D^{-9}(1+\log D)^8)$.

When $t=8$ and $h\le1500\log_b D$ we have $V\le D^{1500}$,
$M=b^{(S-h)/2}$ and $l_i\ge S/8-h\gg D$ for large $D$.
The lattice and polynomial estimates (5)–(8) do not need
(4). Since $K\ll_b V$ and $M$ grows exponentially in $D$,
(7) gives $N\ll_b\log(2K)$, even with the logarithm of $M$
in its last term. Equation (8) then costs at most
$$
 \ll_b H_3 K^{1/2}(\log(2K))^{\kappa+3}
 \ll_b \sqrt V (1+\log D)^{\kappa+3}
$$
per prefix, using $K H_3^2\le H_1H_2H_3H_4$.
By the Chebyshev bound for each of the four prefix primes
there are $O_b(M/D^4)$ prefixes. There are
$O_b((1+\log D)^9)$ near-equal width vectors in all. This proves
the stated logarithmic saving, as powers of $\log D$ are
$O_\epsilon(D^\epsilon)$ for fixed powers.

Finally sum over finitely many heads, $t$, and geometrically
over $D$ as in the cubic note. $\square$

**Limits.** This proof draft relies on the two stated determinant
method results, but no conjecture. It is not a priority claim or
a formal verification. It does not establish existence or
nonexistence in base ten, or convergence at the endpoint for
arbitrarily many distinct prime factors.
