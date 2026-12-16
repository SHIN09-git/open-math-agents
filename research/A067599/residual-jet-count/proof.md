# A high-degree residual estimate inside a fixed-degree threefold

This is a point-counting lemma for use after a first auxiliary
polynomial has been found. It isolates the cost of **high-degree**
surface components; it makes no claim that the low-degree
components are absent. The argument uses the local determinant
method, but also tests a finite jet of **all** the low-degree
functions in question. This limits how many distinct curves can
pass through one residue class.

## Statement

Fix $d\ge2$, $C\ge1$ and $\epsilon>0$. Let
$f\in\mathbb Z[x_1,\ldots,x_4]$ be absolutely irreducible of degree
$d$ and maximum coefficient norm at most $H^C$, $H\ge2$. Take a
set $\mathcal P$ of integral points on $f=0$ of coordinate heights
at most $H$. Assume that no nonconstant polynomial map
$\mathbb A^1_{\mathbb C}\to\{f=0\}$ has image containing any
point of $\mathcal P$. In particular this excludes lines through
those points.

Suppose a polynomial over $\mathbb Q$ of degree at most $D$,
$1\le D\le H^C$, not divisible by $f$, vanishes on $\mathcal P$.
There exists another such auxiliary polynomial $G$, of degree
$\le2D$, with the following property. On the union of the
geometrically irreducible components of $f=G=0$ of degree
greater than a constant $d_0=d_0(d,\epsilon)$, the count of points
of $\mathcal P$ is
$$
             \ll_{d,C,\epsilon}
             H^\epsilon\big(D^3 H^{1/3}+D^5\big).              \tag{1}
$$
The other components have degree at most $d_0$ each and total
degree $O_d(D)$. Empty intersections are permitted. Components
are taken in affine space over $\mathbb C$, with degrees of
their projective closures. All constants below can depend on
the fixed data. One may take $D$ integral by rounding down.

### Input on curves

Any union of curves on $f=0$ of total degree $T\ge1$ contains
$$
             O_\delta\big(H^\delta(TH^{1/3}+T^2)\big)         \tag{2}
$$
points of $\mathcal P$, for each $\delta>0$. Indeed lines
contribute none, and nondegenerate conics meeting $\mathcal P$
cannot be parabolic. The elementary norm argument in
[the quintic note, §3](../quintic-lattice-count/proof.md)
bounds each conic by $O_\delta(H^\delta)$; it works in four
coordinates unchanged by projecting the conic's plane
isomorphically onto two coordinates. For degree $j\ge3$ use the
integer-point bound of
[Binyamini–Cluckers–Novikov, Theorem 2 (27)](https://arxiv.org/pdf/2302.04209#page=7):
$O(j^2 H^{1/j}(\log H)^\kappa)$ per integral curve, increasing
height to at least three if needed. For $j\le\log H$ replace
one factor $j$ by $\log H$ and the exponent by $1/3$; for
$j>\log H$ the height power is bounded. This proves (2).

## 1. A small auxiliary polynomial and equations on each surface

Fix a graded monomial order; the space of polynomials of degree
at most $n$ modulo $f$ has a basis of monomials not divisible by
the leading monomial of $f$, of size
$$
     s_n=\binom{n+4}{4}-\binom{n-d+4}{4}\asymp_d (n+1)^3,
$$
taking the second binomial to be zero for $n<d$. On the basis at
$2D$, evaluation at $\mathcal P$ has rank at most
$s_{2D}-s_D$: multiplying by the given auxiliary polynomial
injects the degree-$D$ space into the evaluation kernel,
since $\mathbb Q[x]/(f)$ is a domain.

Hence a nonzero integer combination $G$ of that basis vanishes
on $\mathcal P$, with coefficient height at most $H^{O(D)}$.
To see this, take independent evaluation rows of rank $r$.
The images of coefficient vectors in $\{0,\ldots,L\}^{s_{2D}}$
have at most $(2Ls_{2D} H^{2D}+1)^r$ values. For
$L=\lceil H^{cD}\rceil$ with $c$ sufficiently large this is
less than the number of vectors, since $s_D/s_{2D}$ is bounded
below and $\log D\ll\log H$. Subtract two vectors. In particular
$G$ is not a multiple of $f$. By the hypersurface section theorem
and Bézout the nonempty intersection is a union of surfaces of
total degree $\le2dD$.

Let $J>d$ be a fixed integer to be chosen later, and put $d_0=dJ$.
For one of the irreducible surface components $S$ of degree
$e>d_0$, we construct an integer polynomial $R$ of degree $O(D)$
and coefficient height $H^{O(D)}$ such that $R$ vanishes on $S$
and the Jacobian of $f,R$ has rank two generically on $S$.
Indeed $S$ is not contained in the singular locus of $f=0$ by
Bézout. Choose $k$ with $f_k=\partial_k f$ not identically zero
there. Use the tangent derivations
$$
                 D_i=f_k\partial_i-f_i\partial_k\quad(i\ne k).
$$
At a point of $S$ with $f_k\ne0$ these give a basis of tangent
directions on the smooth threefold. In local coordinates obtained
by dropping coordinate $k$ they act as $f_k$ times the coordinate
derivatives on it.

The vanishing order of $G$ on this threefold at such a point
is finite and at most $2dD$. Indeed the germ is nonzero by
irreducibility. Restrict the three local coordinates to a general
line through the point: the first nonzero homogeneous part stays
nonzero on that direction. This imposes two affine linear
equations in the ambient space, and on the resulting plane the
isolated local intersection multiplicity of $f,G$ is this order,
at most $2dD$ by plane Bézout (remove any common components
away from the point). Consequently some word of at most $2dD$
tangent derivatives of $G$ does not vanish identically on $S$.
Take such a word of shortest length and omit the last operation
to get $R$. This proves the rank assertion, even for a multiple
component of the original intersection. At each operation degree
increases by $O_d(1)$ and the coefficient norm by a factor at
most $H^{O(1)}$, as is seen using the fixed degree of $f$ and
$D\le H^C$. This proves the stated bounds.

## 2. A bounded jet test

Choose a two-column Jacobian minor $\Lambda$ of $f,R$ nonzero
generically on $S$. By Cramer's rule there are two polynomial
tangent derivations $T_1,T_2$ of $f=R=0$ which act on the two
remaining coordinates as $\Lambda$ times the coordinate
derivatives. Their coefficients are integral Jacobian minors
of degree $O(D)$ and height $H^{O(D)}$. They preserve the ideal
$(f,R)$ by the determinant identity. They induce derivations
of $\mathbb C(S)$, since near a generic point with $\Lambda\ne0$
the equations give a smooth surface, with $S$ its local component.

Let $h_1,\ldots,h_s$ be the monomial basis modulo $f$ of degrees
at most $J$, where $s=s_J$. These are linearly independent
over $\mathbb C$ on $S$: a nonzero combination would cut
surfaces of total degree at most $dJ<e$. Among the rows
$$
                  (T h_1,\ldots,T h_s)
$$
for words $T$ in the two derivations of length at most $s-1$,
including the identity, there are $s$ whose determinant $W$
is not identically zero on $S$.

Indeed over $\mathbb C(S)$ the successive row spans have starting
dimension one. If a span stops growing it is stable under both
derivations, by the product rule, hence all further spans agree.
A stable proper span would have a nonzero relation among columns,
with constant coefficients: choose independent pivot columns
and write another column in them. Differentiate each row's
equality and subtract the equality for its differentiated row.
Independence forces both derivatives of every coefficient to
vanish. Such a rational function is constant, by the two local
coordinates on a smooth open chart and irreducibility. Applying
the relation to the original row contradicts independence.
This proves the determinant assertion.

The polynomial $W$ is integral, of degree $O_J(D)$ and height
$H^{O_J(D)}$, as only boundedly many operations are used.
Write $B_S=W\Lambda$. Exceptional points of $S$ with $B_S=0$
lie on curves of total degree $O_J(e D)$ by Bézout. Summing
over $S$ gives degree $O_J(D^2)$, costing
$O_\delta(H^\delta(D^2 H^{1/3}+D^4))$ by (2).

## 3. Good primes and a local determinant

Fix a small $\delta>0$ in terms of $\epsilon$, and let
$P=D H^\delta$. For all sufficiently large $H$, every remaining
point $z$ of $S$ has $\gg P/\log P$ primes $p$ in $[P,2P]$ with
$B_S(z)\not\equiv0\bmod p$. Indeed this nonzero integer has
logarithm of absolute value $O_J(D\log H)=o(P)$; apply the
prime number theorem. The choice of $J$ below is fixed before
taking $H$ to infinity.

For each $p$, at most $O(e p^2)$ residue classes are occupied
by integral points of $S$. Here no good reduction assertion
about $S$ is needed. Take one representative of each class.
They have linearly independent evaluation rows over $\mathbb Q$
on polynomials of degree at most $4(p-1)$: modulo $p$ the
products $\prod_i(1-(x_i-z_i)^{p-1})$ separate the classes.
On the projective closure of $S$, sections of degree $k$ have
dimension at most $1+k+e k(k+1)/2$. In fact restrict successively
to an integral general hyperplane section by Bertini, and from
that curve to a hyperplane section of length $e$. The curve
has at most $1+ej$ sections in degree $j$ by the hyperplane
exact sequence, and summing this inequality proves the surface
bound. Homogenization now gives the claimed count of classes.

In one good class represented by $z$, the equations $f=R=0$
give a graph in two variables on the $p$-adic ball, since
$\Lambda(z)$ is a unit. More explicitly translate by $z$ and
solve for the two dependent coordinates by formal power series
in the other two with coefficients in $\mathbb Z_p$ and zero
constant term. At each homogeneous degree the same invertible
Jacobian matrix determines the next coefficients. The series
converge for arguments in $p\mathbb Z_p$; uniqueness in the ball
follows by subtracting two solutions and using the Jacobian
matrix modulo $p$. Thus the basis functions $h_i$ have integral
power series expansions in these two arguments.

On any $s$ points in the class the $s$-rowed evaluation determinant
is divisible by $p^L$ where $L$ is the sum of degrees of the
$s$ smallest monomials in two variables, in increasing total
degree. Expand the columns by the convergent series: repeated
monomials give zero and a monomial of degree $j$ gives divisibility
by $p^j$. Equivalently truncate modulo $p^L$ first.
Here $L\gg s^{3/2}$ whereas $s\asymp_d J^3$. Choose $J>d$
large enough that $\delta L>(J+1)s$.
The archimedean bound $s!H^{Js}$ is then less than $p^L$ for
large $H$, forcing all such determinants to vanish. Thus some
**primitive** integral combination $A$ of the $h_i$ vanishes
on the class, also if it contains fewer than $s$ points.
It cannot vanish identically on $S$.

## 4. Why the number of relevant curves is bounded

Intersect $S$ with $A=0$. The total degree of these curves is
at most $eJ$. The following refinement is crucial: **at most
$s-1$ distinct geometrically irreducible components defined over
$\mathbb Q$ can contain a point of this class**. An estimate
just using the total degree in the small-curve term would lose
another factor of $D$.

To prove the refinement work in the local ring
$$
 \mathcal O=\big(\mathbb Z[x_1,\ldots,x_4]/(f,R)\big)_{\mathfrak m},
 \qquad \mathfrak m=(p,x_1-z_1,\ldots,x_4-z_4)
$$
using the same letter for its maximal ideal. This is a regular
local ring of dimension three: in the ambient regular local
ring of dimension five the two equations are independent modulo
the square of the maximal ideal, by the unit Jacobian minor.
They are therefore part of a regular system of parameters.
In particular $\mathcal O$ is a domain and a
[unique factorization domain](https://stacks.math.columbia.edu/tag/0AG0).

Each of the indicated rationally defined curves gives a distinct
height-one prime in this ring containing $A$. Indeed contract
its prime ideal from $\mathbb Q[x]$ to $\mathbb Z[x]$.
The contraction contains $f,R$ and lies in the indicated
maximal ideal because the curve has an integral point in the
class. It survives localization, and distinct contractions stay
distinct. Its height in $\mathcal O$ is one: we can invert $p$
to check this since the prime does not contain $p$, then work
on the smooth surface chart $\Lambda\ne0$ in characteristic
zero, where the curve has codimension one.

If there were at least $s$ of these primes, unique factorization
would imply $A\in\mathfrak m^s$. Each $T_i$ acts on this local
ring by the quotient rule and sends $\mathfrak m^q$ into
$\mathfrak m^{q-1}$ for $q\ge1$. All the derivatives used for
$W$ would then annihilate $A$ modulo $\mathfrak m$, contradicting
the invertibility of the jet matrix modulo $p$ and primitivity
of the coefficient vector of $A$. This proves the refinement.

Each other geometrically irreducible curve of degree $j$, not
defined over $\mathbb Q$, contributes at most $j^2$ rational
points by intersection with a distinct conjugate; all components
are defined over $\overline{\mathbb Q}$. The sum of these squares
is $O_J(e^2)$. For the bounded number of remaining curves the
individual estimates in (2) give a total cost per class of
$$
            O_\delta\big(H^\delta(H^{1/3}+e^2)\big).
$$
For clarity, for $3\le j\le\log H$ absorb $j^2$ and the logarithms
into $H^\delta$; for larger $j$ only the logarithms cost a loss.
Conics were handled separately.

## 5. Summation

Multiply the last bound by $O(e P^2)$ classes. Summing over
primes in $[P,2P]$ and dividing by the number good for each
point costs only a constant by §3. Thus the count for all high
components, outside the exceptional curves, is
$$
 \ll_\delta H^\delta P^2
          \sum_S e(H^{1/3}+e^2)
 \ll_\delta H^{3\delta}(D^3 H^{1/3}+D^5)
$$
since $\sum e\le2dD$. Add the exceptional curves of §2, take
$3\delta\le\epsilon$ and absorb bounded $H$ into the constant.
This proves (1). $\square$

**Limits.** This is a proof draft, not a formal verification or
a claim of priority. It concerns a selected replacement auxiliary
polynomial, not every prescribed high-degree component. It does
not estimate the low-degree components and assumes the stated
polynomial-map exclusion and polynomial coefficient heights.
