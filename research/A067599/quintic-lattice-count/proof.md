# Quintic tails by height-preserving sections

For $n=\prod p_i^{a_i}\ge2$ in strictly increasing order of the
primes, concatenate the ordinary base-$b$ digit strings of
$p_1,a_1,p_2,a_2,\ldots$ **including every exponent one**, and
write $E_b(n)$ for the resulting integer. The decimal problem is
[OEIS A067599](https://oeis.org/A067599). Put
$$
 F_{b,\le k}(X)=\#\{2\le n\le X:E_b(n)=n,\ \omega(n)\le k\},
$$
where $\omega$ counts distinct prime factors.

**Theorem.** With no conjectures, for each fixed integer $b\ge2$
and $0<\epsilon<1$,
$$
 \begin{aligned}
 F_{b,\le10}(X)&\ll_b X^{1/2-1/20000},\\
 F_{b,\le11}(X)&\ll_{b,\epsilon} \frac{\sqrt X}{(\log X)^{8/3-\epsilon}}.
 \end{aligned}                                                 \tag{1}
$$
In particular, by dyadic summation,
$$
 \sum_{\substack{n>X,\ E_b(n)=n\\ \omega(n)\le11}} n^{-1/2}
        \ll_{b,\epsilon}(\log X)^{-5/3+\epsilon}\qquad(X\ge3).
$$
This continues the [quartic argument](../quartic-lattice-count/proof.md).
We section **before** constructing the auxiliary polynomial. Two
features are important: the sections retain most of the logarithmic
height of the primitive leading form, and a conic through the
region in question cannot be parabolic.

## 1. Setup

We recall the head reduction. For $Y/b\le n<Y$, $Y=b^D$,
write $\ell$ for digit length. Each block contributes at most
$b^2a/p^{a-1}\le b^2$ to the product $Y/n>1$ of digit-scale to
prime-power ratios. Thus $p^{a-1}<a b^{22}$ for $\omega(n)\le11$;
both $a,p$ are bounded when $a\ge2$. There must be such a block,
since appending a singleton to code $e$ gives
$b(e b^{\ell(p)}+p)+1>b(e+1)p$. The head through the last
repetition ranges over a finite set depending only on $b$.

Fix that head, its product $m_0$ and width $w_0$. Let the remaining
$t\le10$ singleton primes have lengths $l_1\le\cdots\le l_t$.
For $t\le7$ the cubic and quartic notes already give
$O_b(Y^{1/2-1/1200})$ per stratum, also for these heads: their
proofs use only finiteness of the head list and $t\le7$ here.
Assume $8\le t\le10$. Fix the lengths and put
$$
 r=t-5,\quad S=D-w_0-t=\sum_i l_i,\quad
 s=\sum_{i\le r}l_i,\quad h=S-2s\ge(10-t)S/t,\quad
 M=b^s,\quad V=b^h.
$$
Then $Y\asymp_b M^2 V$. Appending the first $r$ singleton primes
to the head gives a prefix with product $m\asymp_b M$ and code
$e$ determined by $m$. Only $(m,b)=1$ matters since the final
digit is one. For the final five primes write $P_i=b^{l_{r+i}}$,
$\prod P_i=MV$, $P_i/b\le x_i<P_i$. Expansion gives
$$
 m\prod_{i=1}^5x_i=E+A x,\quad
 A_i=b^{6-i}\prod_{j>i}P_j,\qquad
 E=e b^5\prod P_i+\sum_i A_i/b.                               \tag{2}
$$
Regard $A$ as a row. Its entries are units modulo $m$ and
$A_i/A_{i+1}=bP_{i+1}$.

Exactly as in [the quartic note, §2](../quartic-lattice-count/proof.md)
in this fixed dimension, a feasible $m$ gives the following
description. Fix a solution $x^0$. For an integral basis matrix
$B$ of $\{v\in\mathbb Z^5:m\mid A v\}$ every solution is
$$
 x=x^0+B u,\qquad u\in\mathbb Z^5,\quad |u_i|\le H_i,\quad
 K=H_1\ge\cdots\ge H_5\ge1,\qquad \prod H_i\ll_b V.            \tag{3}
$$
If $K>1$, some nonzero lattice vector has $|v_i|\ll P_i/K$.
Indeed scale down by $P_i$ in each coordinate; in the small
cube $[-1/4,1/4]^5$ the multiples $Av$ of $m$ are all distinct
by the successive ratios above, and of size $O_b(MV)$. Use
shortest vectors in consecutive orthogonal projections with
back-reduced lifts, just as in the [cubic note, §2.1](../cubic-lattice-count/proof.md):
successive orthogonal lengths have ratio at least $\sqrt3/2$,
so coefficients of bounded scaled vectors are bounded by constant
multiples of the inverse lengths; sufficiently small multiples
already fit in the small cube. This proves (3) and the short
vector assertion.

Every row $B_i$ of $B$ is primitive since the corresponding
coordinate projection of the lattice is surjective (adjust a
different coordinate modulo $m$). Also
$\prod_i |B_i|\ge|\det B|=m$ by Hadamard and the index.

## 2. A bounded family of three-dimensional sections

We prove the following uniformly in $B,A$. One can choose an
integer $2\times3$ matrix $P$ with absolutely bounded entries
so that on every affine section
$$
             u=J v+(0,0,0,w_1,w_2)^t,\qquad
 J=\begin{pmatrix}I_3\\P\end{pmatrix},
 \qquad w\in\mathbb Z^2,                                    \tag{4}
$$
the primitive equation derived from (2) in $v$ is absolutely
irreducible of degree five, and its top homogeneous part has
maximum coefficient norm $\gg m^{99/100}$. There are only
$O(K^2)$ choices of $w$ to consider and $|v_i|\le K$ by (3).

**Choice of direction.** The six rows $B_i$ and $AB$ are
pairwise linearly independent because $B$ is invertible and every
$A_i$ is nonzero. Choose $205$
candidate matrices $P_j=P_*+j Q$, $1\le j\le205$, such that

* after multiplication on the right by $J_j=(I_3;P_j)$ these six
  rows are still pairwise independent for each $j$;
* $Q$ has rank two, so $[J_j\,J_k]$ has rank five for $j\ne k$;
* for each row $R=B_i=(R',R'')$ with last two entries
  $R''\ne0$, the two rows $R'+R''P_*$ and $R'' Q$ are independent.

This can be done with absolute bounds on all entries of $P_*,Q$.
For each independence test require that the sum of squares of
the two-rowed minors be nonzero. For the first condition this is
a nonzero polynomial: two independent rows have independent
restrictions to some three columns of vectors, and these vectors
can be perturbed to make their top $3\times3$ block invertible,
then normalized to $I_3$. For fixed $j$, $P_*+jQ$ can be any
matrix. For the last condition the two rows can be prescribed
arbitrarily by choosing $P_*,Q$, since $R''\ne0$. Take the
product of the tests, including the rank condition. It is a
nonzero polynomial of absolutely bounded total degree $d$,
so some point of the grid $\{0,\ldots,d\}$ in each entry
avoids its zero set by elementary polynomial interpolation.

For a primitive row $R=B_i$, let $g_j(R)$ be the positive gcd of
the three entries of $R J_j$. For $j\ne k$ the joint gcd
$(g_j(R),g_k(R))$ divides a nonzero five-rowed minor of
$[J_j\,J_k]$ by the adjugate identity and primitivity of $R$;
hence it is absolutely bounded. If $R''=0$ then every $g_j=1$.
Otherwise each $g_j$ divides the **same** nonzero minor of the
two rows in the last test, since replacing the first by
$R'+R''P_*+jR''Q$ preserves that minor. It is $O(|R|^2)$.
Thus
$$
                      \prod_j g_j(R)\ll |R|^2 .               \tag{5}
$$
Indeed the product of positive integers divides their lcm times
the product of all pairwise gcds, by comparing prime valuations.

Also the rank-five test and bounded integer entries give
$|RJ_j|+|RJ_k|\gg|R|$ by the same matrix inversion. For each
$B_i$ discard at most one candidate to ensure
$|B_i J_j|\gg|B_i|$. At least $200$ remain. By (5) some remaining
$j$ has
$$
                 \prod_i g_j(B_i)\ll
                    \Big(\prod_i |B_i|\Big)^{1/100}.
$$
Use this $J_j$ as $J$. After substitution in (2) and division by
$m$, the polynomial is integral by (3). Its leading term is
$\prod_i(B_i J v)$, whose content is exactly $\prod_i g_j(B_i)$
by Gauss's lemma, and whose norm is $\gg\prod_i |B_i|$ by
compactness after normalizing the rows (a product of nonzero
forms is nonzero). The full polynomial's content divides that
of its leading term. Taking primitive part leaves top norm
$\gg(\prod_i |B_i|)^{99/100}\ge m^{99/100}$ up to an absolute
factor, independent of $w$.

**Irreducibility on every section.** Over $\mathbb C$ the equation
has the form $\prod_{i=1}^5 L_i-L=0$ for affine linear forms,
with all six leading linear forms pairwise independent by the
first test. If the polynomial factors, group factors into two.
Their top forms split the five distinct leading factors into two
nonempty groups. After rescaling, write the group products of
the actual affine $L_i$ as $U_0,V_0$, and the putative factors
as $U,V$ with the same respective top parts.

Comparing the homogeneous terms of $UV$ and $U_0 V_0$ with
degree drops $1,2,3$ successively forces the corresponding
pieces of both factors to agree. Indeed at each drop the top
part of $V_0$ times the difference on the $U$ side plus the
top part of $U_0$ times the difference on the $V$ side is zero;
coprimality and the smaller degrees force both differences zero
(missing pieces are zero). For group sizes $2,3$ this gives
$UV=U_0V_0$, impossible. For sizes $1,4$ the linear factor
would be one of the actual $L_i$, so would divide $L$, again
impossible. This proves the section assertion.

## 3. No parabolic conics; the other conics

The hypersurface (2) contains no complex affine line through a
positive real point, by the same degree argument as for four
slots. More generally there is no **nonconstant polynomial map**
from the affine line into it whose image contains a positive
point. All coordinate polynomials would be nonzero. Two or more
nonconstant coordinates make the degree of the product larger
than the maximum degree on the right. With just one varying
coordinate $x_i$, the constant remainder
$E+\sum_{j\ne i} A_jx_j$ would have to vanish, impossible.
Injective affine substitutions preserve this obstruction.

We detail the resulting uniform bound on a geometrically
irreducible affine conic meeting the positive physical region,
in a section (4). It has
$$
                     O_\eta(K^\eta)
$$
integral points with coordinate heights at most $K$, for every
$\eta>0$. A conic lies in a plane; project to two of the
coordinates giving an affine isomorphism on that plane. The
quadratic homogeneous part cannot be a square up to scalar
over $\mathbb C$: otherwise after an invertible affine change
the equation is a parabola, giving a polynomial parametrization
(the coefficient transverse to the square must be nonzero by
irreducibility).

If there are at most four points, we are done. Otherwise five
distinct projected integer points determine the plane quadratic
up to scale by Bézout. Taking minors gives an integral equation
of height $O(K^{10})$. By a bounded invertible integral change
we may assume the coefficient of the first square is nonzero,
using directions $(1,0),(0,1),(1,1)$. Completing the square
twice and clearing denominators transforms the equation by an
injective integral affine map to
$$
                   U^2-\Delta W^2=T,
$$
where $\Delta,T$ are nonzero integers (nondegenerate top and
irreducibility) and $|\Delta|,|T|,|U|,|W|\ll (2K)^C$ for
absolute $C$. For example, for
$a x^2+b'xy+c y^2+d x+e' y+f'=0$, put
$\Delta=(b')^2-4ac$, $g=b'd-2ae'$, $j=d^2-4af'$,
$U=\Delta y+g$, $W=2ax+b'y+d$ and $T=g^2-\Delta j$.

If $\Delta$ is a square, factor and use the divisor bound.
Otherwise extract its square part into $W$, so $\Delta$ is
squarefree. Fix $\gcd(U,W)$ (its square divides $|T|$),
and divide through to obtain $u^2-\Delta v^2=n$ with
$(u,v)=1$. Then $v$ is a unit modulo $|n|$ and
$u/v\bmod |n|$ is a square root of $\Delta$ (one class for
$|n|=1$). There are at most $4\cdot2^{\omega(|n|)}$ classes:
for an odd prime not dividing $\Delta$ use the two linear
factors of the difference of squares, for powers of two at
most four unit roots by the same argument, and a prime dividing
the squarefree $\Delta$ cannot occur beyond the first power
in the modulus if roots exist.

Two solutions in one class give a quotient of
$u+v\sqrt\Delta$ values in $\mathbb Z[\sqrt\Delta]$ of norm one,
by multiplying by the conjugate and using the congruences.
There are at most four such units for negative $\Delta$.
For positive $\Delta$ the absolute values of distinct solutions
apart from sign are separated by a factor at least $2+\sqrt3$:
a norm-one unit of absolute value greater than one has integer
part of absolute value at least two in the quadratic basis.
The solution values have absolute value between reciprocal
polynomial and polynomial bounds in $2K$, using the conjugate
and nonzero integral norm. This costs $O(\log(2K))$ per class.
The elementary divisor bound now proves the conic estimate.

## 4. Determinant estimate

On each section (4) use
[Castryck–Cluckers–Dittmann–Nguyen, Proposition 4.2.1](https://arxiv.org/pdf/1904.13109#page=17)
with dimension two, degree five and height $2K$. By the top
norm bound of §2 this supplies an auxiliary polynomial of
degree at most
$$
 N\ll_b 1+\log(2K)+K^\alpha M^{-99\alpha/1000}\log(2KM),
 \qquad \alpha=1/\sqrt5,                                     \tag{6}
$$
not divisible by the primitive quintic, vanishing at its integral
points of the required height. Here one uses the first alternative
in the minimum in that proposition and absorbs
$z^{-\alpha/10}\log(2+z)$ for $z$ the top norm divided by
$M^{99/100}$, bounded away from zero.

Over $\mathbb C$ the intersection is empty or a union of curves
of total degree at most $5N$ by the hypersurface section theorem
and Bézout. Lines contribute nothing, conics contribute
$O_\eta(N K^\eta)$ by §3. For each degree $j\ge3$ use
[Binyamini–Cluckers–Novikov, Theorem 2 (27)](https://arxiv.org/pdf/2302.04209#page=7),
giving $O(j^2(2K)^{1/j}(\log(2K))^\kappa)$ points per integral
curve, enlarging height to three if needed. For $j\le\log(2K)$
replace one $j$ by $\log(2K)$ and $1/j$ by $1/3$ in the
exponent; for larger $j$ the height power is bounded.
Accounting for all $O(K^2)$ sections, the cost per prefix is
$$
            \ll_{b,\eta} K^{2+\eta}(N K^{1/3}+N^2).             \tag{7}
$$

## 5. Averaging and widths

First suppose $h\ge S/40$. If $P_1\le V^{23/50}$, move the
first free slot into the prefix. The new four-slot parameters
are $M'=M P_1$, $V'=V/P_1^2=b^{h'}$, $h'\ge(2/25)h\ge S/500$.
The fixed-width estimate (3) of the [quartic note](../quartic-lattice-count/proof.md)
applies with these parameters, even though there can now be
more prefix primes. Indeed its only use of their number in
that estimate is to count admissible divisors in §4 there.
Here $M'V'\le(V')^{500}$, so the elementary divisor bound gives
$O_{b,\eta}((V')^\eta)$ choices per short vector, with no
near-equal case needed. All prefixes are still determined by
their integer products, and $m'\asymp_b M'$ because their count
of singleton blocks is bounded. Thus the cost is
$$
 \ll_b M'(V')^{247/500}
       \le b^{S/2-3h/6250}.                                   \tag{8}
$$

Otherwise $P_1>V^{23/50}$ so $M>V^{13/10}$. For
$V^{1/5}\le U\le V^{23/50}$, the number of feasible prefixes
with $K\ge U$ is
$$
                \ll_{b,\eta} M V^{1+\eta}/U^5 .              \tag{9}
$$
Indeed (3) gives a nonzero vector with $|v_i|\ll P_i/U$;
there are $O_b(MV/U^5)$ possibilities since $P_i\ge U$.
For large $V$ they are in the small scaled cube, so
$0<|Av|\ll_b MV\le b^S$ by injectivity. This integer is
independent of the prefix and divisible by $m$. Use
$b^S\le V^{40}$ and the divisor bound.

For $K\ge V^{23/50}$ use (9) and the trivial $O_b(V)$ cost
per prefix from (3), giving $O_{b,\eta}(M V^{-3/10+\eta})$.
For smaller $K$ put $L=\max(1,K/V^{1/5})$. By (6),
$$
               N\ll_b L^{448/1000} V^{32/1000}\log(2V).
$$
Indeed $\alpha<448/1000$ and
$(448/1000)(1/5-(99/1000)(13/10))<32/1000$; as in (6) the
excess $M/V^{13/10}$ absorbs its own logarithm. Thus (7) costs
$\ll_{b,\eta} L^3 V^{7/15+32/1000+\eta}$ for every sufficiently
small $\eta>0$ (the second term has exponent
$2/5+64/1000$ before losses). In dyadic bins
$L_0\le L<2L_0$ we have $O_{b,\eta}(M V^\eta L_0^{-5})$
prefixes by (9), or trivially when $L_0=1$. Sum geometrically,
choosing $\eta$ small since $7/15+32/1000<499/1000$.
This gives $\ll_b M V^{499/1000}$, which also satisfies (8).

For $t\le9$, $h\ge S/9$, so (8) with polynomially many width
vectors gives $O_b(Y^{1/2-1/20000})$ since
$3/(6250\cdot9)>1/20000$. For $t=10$, $h\ge S/40$ likewise
gives a power saving stronger than the logarithms in (1).

## 6. Near-equal widths

The remaining case is $t=10$, $0\le h<S/40$. Then
$h=\sum_{i=1}^5(l_{11-i}-l_i)\ge l_{10}-l_1$,
so all lengths are within $h$ of $S/10$, in particular greater
than $3S/40$. Hence $P_i\ge V^3$,
$M=b^{(S-h)/2}\ge V^{39/2}$. As $K\ll_b V$, (6) gives
$N\ll_b 1+\log(2K)$, absorbing the final term including its
logarithm. Thus the cost (7) is $\ll_{b,\rho}K^{7/3+\rho}$ for any
$0<\rho\le1/30$, taking $\eta$ small relative to $\rho$.

Use the same $L,L_0$ as in §5. There are
$$
                 \ll_b M\min(D^{-5}, L_0^{-5})               \tag{10}
$$
prefixes per bin. The first bound is Chebyshev's estimate for
each of five primes of length $\gg D$. For the second use the
short-vector argument of (9) with $U=L_0V^{1/5}$ when $L_0>1$.
It applies up to $K\ll_b V$ since all $P_i\ge V^3$. The possible
prefix products dividing $|Av|$ now number only $O_b(1)$:
their five primes are all at least $b^{3S/40-1}$, while
$|Av|\ll_b b^S$ is nonzero. Bounded $V$ means bounded $L$
and needs only the trivial $O_b(M)$ for the second bound.

The dyadic sum of $L_0^{7/3+\rho}\min(D^{-5},L_0^{-5})$ is
$O(D^{-8/3+\rho})$ by splitting at $D$. With
$\rho=\min(\epsilon,1/30)$ the cost per length vector is
$$
 \ll_{b,\epsilon} M V^{7/15+\rho/5}D^{-8/3+\rho}
 \le b^{S/2-h/50}D^{-8/3+\epsilon}
$$
up to a constant. For each $h$ there are at most $(2h+2)^{10}$
vectors, so the sum converges geometrically. Summing over
heads, $t$, and digit strata proves (1). $\square$

**Scope.** This is a proof draft using the two cited determinant
method inputs. No assertion of priority, formal verification or
external review is made. It does not decide decimal existence
or the unrestricted inverse-square-root series.
