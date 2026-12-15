# A counting bound for fixed points in every fixed base

Fix an integer base $b\ge2$. For $n\ge2$ write its prime factorization
in **increasing prime order**. Let $E_b(n)$ be the number obtained by
concatenating the base-$b$ expansions of each prime followed by its
exponent, with no leading zeroes, **including exponent one**.
For $b=10$ this is [OEIS A067599](https://oeis.org/A067599).

**Theorem.** Unconditionally, as $X\to\infty$,
$$
F_b(X):=\#\{2\le n\le X:E_b(n)=n\}\ \ll_b\ X^{5/9}.
$$
The count includes every possible number of prime factors and all
positive exponents. There is no assumption that any fixed point exists.

The proof uses two different pieces of information from the same cut
in the digit string. The prefix of the code confines the number to
an interval, and its prime-power product divides the number. The
first argument below uses the prefix **including** the block crossing
the middle of the string. The second argument uses the prefix **before**
that block and the linear congruence on all remaining prime digits.
It translates solutions along a short integer vector and limits their
multiplicity by the degree of a polynomial.

## 1. Small and large blocks

Write $\ell(v)$ for the number of base-$b$ digits in a positive integer
and $V(v)=b^{\ell(v)}$. A block $p^a$ contributes $\ell(p)+\ell(a)$
digits. Its scale divided by its product satisfies
$$
\frac{V(p)V(a)}{p^a}\le b^2\frac{a}{p^{a-1}}
\le b^2,\qquad
\frac{V(p)V(a)}{p^a}\le\frac{2b^2}{p}\quad(a\ge2),
$$
since $a\le2^{a-1}$. Write $D=\ell(n)$ and $k$ for the number of
distinct primes. We have $k=o(D)$ uniformly as $D\to\infty$, since
$k!\le n<b^D$ and $k!\ge(k/2)^{\lfloor k/2\rfloor}$ for $k\ge2$.
Multiplying the block ratios gives $b^D/n>1$ at a fixed point.
Consequently every prime appearing with exponent at least two is
less than $2b^{2k}$. Also $a\le D\log_2 b$ for every exponent.
Thus **every block of exponent greater than one has length $o(D)$**.

Any prefix consisting of complete blocks of total width $u$ has product
$M$ satisfying
$$
 b^{u-2k}\le M<b^{u+2k}.
$$
The lower bound follows by applying the scale estimate to the prefix.
For the upper bound apply it to the suffix product $n/M$ and use
$n<b^D$. The empty prefix has product 1, width 0 and code 0.

Take the first block whose right end reaches or passes the middle
of the code. Let $w$ be the preceding width and $h$ the width of that
block; thus $w<D/2\le w+h$. If $h\le D/20$, use the prefix ending
at $u=w+h$. It has product $M\ge b^{D/2-o(D)}$ and
$M\le b^{11D/20+o(D)}$. For fixed $M$ its code is unique by prime
factorization. The completed numbers of $D$ digits lie in a single
interval of length $b^{D-u}$ and are multiples of $M$, giving at most
$1+b^{D-u}/M=b^{o(D)}$ possibilities. Here and throughout, factors
bounded by a constant can be absorbed in $b^{o(D)}$. This case gives
at most $b^{11D/20+o(D)}=o(b^{5D/9})$ integers. The estimates are uniform
in the choice of position; summing over at most $D$ positions would
not change the conclusion.

Now assume $h>D/20$ and take $D$ sufficiently large in terms of $b$.
The crossing block has exponent one by the preceding paragraph. Its
prime already has $h-1$ digits. All later primes are larger, so their
exponents are one too. Include the crossing block in a terminal group
of $t$ blocks with lengths
$$
 h=h_1\le\cdots\le h_t,\qquad \sum_i h_i=D-w.
$$
Here $1\le t<20$. All constants below may depend on $b,t$, never on
the particular lengths or on $D$.

## 2. Two bounds at fixed widths

Write $m$ for the product before the terminal group, $e$ for its
code, and $p_i$ for the $t$ terminal primes. Put $P_i=b^{h_i-1}$.
Then $P_i/b\le p_i<P_i$, so
$$
 b^{w+t-1}<m<b^{w+2t},\qquad
 \prod_i P_i=b^{D-w-t}.
 \tag{1}
$$

If $t=1$, the equation reads $(m-b)p_1=e b^{h_1}+1>0$.
There is at most one solution per $m$, giving $O_b(b^{D/2})$
possibilities after summing the geometric series over $w<D/2$.
Assume $t\ge2$.

**First bound.** Use the product $M=mp_1$ through the crossing
block. The same argument as in (1) on the $t-1$ remaining blocks gives
$$
 b^{w+h+t-2}<M<b^{w+h+2(t-1)} .
$$
In particular $M>b^{D/2}\ge b^{D-w-h}$, so at most one multiple of
$M$ can have the required prefix at this total width. The number for
these widths is therefore
$$
 O_b(b^{w+h}).                                             \tag{2}
$$

**Second bound.** For a fixed $m$, concatenate the remaining blocks.
Set $C_i=b^{1+\sum_{j>i}h_j}$ and
$A=e\,b^{D-w}+\sum_i b^{\sum_{j>i}h_j}>0$.
The fixed point equation and a necessary congruence are
$$
 m\prod_i p_i=A+\sum_i C_i p_i,\qquad
 A+\sum_i C_i p_i\equiv0\pmod m .                         \tag{3}
$$

Put $H=b^{(D-2w)/t}>1$. The integer vectors with
$0\le z_i\le\lfloor b^3 P_i/H\rfloor$ number strictly more than
$$
 b^{3t}\prod_i P_i/H^t = b^{w+2t}>m.
$$
Two vectors therefore agree under $\mathbf z\mapsto\sum_i C_i z_i\bmod m$.
Their difference $\mathbf v\ne0$ satisfies
$$
 \sum_i C_i v_i\equiv0\pmod m,\qquad |v_i|\le b^3P_i/H.
$$
No invertibility of $b$ modulo $m$ is used.

From each solution form the vectors $\mathbf z=\mathbf p+j\mathbf v$
for $0\le j\le\lfloor H\rfloor$. They obey the congruence in (3)
and lie in $-b^3 P_i\le z_i\le(1+b^3)P_i$. The number of such
congruence vectors is $O_b(1+b^{D-w}/m)=O_b(H^t)$. Indeed split
each coordinate interval into $O_b(1)$ intervals of at most $P_i$
consecutive integers. In each resulting box the map
$\mathbf z\mapsto A+\sum C_i z_i$ is injective: divide an equality
of two sums by $C_t$ and reduce modulo $b^{h_t}$ to identify the last
coordinate, then work backwards. The span of the image is
$O_b(b^{D-w})$ since $C_iP_i=b^{\sum_{j\ge i}h_j}$.
Count the multiples of $m$ in this span.

Each translated vector can arise from at most $t$ pairs $(\mathbf p,j)$.
In fact $j$ must be a root of
$$
 m\prod_i(z_i-jv_i)-A-\sum_i C_i(z_i-jv_i).
$$
If any unchanged coordinate is not positive, the vector has no
positive preimage. Otherwise, with two or more nonzero $v_i$ the
degree is exactly their number. With just one varying coordinate
$x=z_i-jv_i$ this is an affine polynomial in $x$ with strictly negative
constant $-A-\sum_{l\ne i}C_l z_l$, hence cannot vanish identically
either. Every $j$ specifies the original vector uniquely.

We have at least $H$ translates per solution and multiplicity at most
$t$, giving $O_b(H^{t-1})$ solutions per $m$. Sum over $m$ using (1):
$$
 O_b\!\left(b^{w+(D-2w)(t-1)/t}\right).                    \tag{4}
$$

## 3. Optimizing and summing without a logarithmic loss

Since $h\le(D-w)/t$, the exponent in (2) is at most
$(D+(t-1)w)/t$, increasing in $w$. That in (4) is
$((t-1)D-(t-2)w)/t$, nonincreasing in $w$. Their minimum is bounded
by their common value at $w=(t-2)D/(2t-3)$, namely
$$
 \frac{t^2-t-1}{t(2t-3)}D.
$$
The coefficient is $1/2$ for $t=2$, $5/9$ for $t=3$, and at most
$11/20$ for $t\ge4$ (equivalent to $(t-4)(2t-5)\ge0$).
All cases except $t=3$ absorb the polynomially many choices of widths
into the strict exponent gap.

For $t=3$ put $\Delta=w-D/3$ and $\eta=(D-w)/3-h\ge0$.
The two actual exponents are
$$
 5D/9+2\Delta/3-\eta,\qquad 5D/9-\Delta/3.
$$
Their minimum is at most $5D/9-(|\Delta|+\eta)/6$: for negative
$\Delta$ use the first, otherwise use one sixth of the first plus
five sixths of the second. For fixed $w,h$, the number of choices of
$h_2,h_3$ is at most $1+3\eta$ since their excesses over $h$
sum to $3\eta$. The sum of $(1+3\eta)b^{-(|\Delta|+\eta)/6}$ over
$\Delta,\eta\in\frac13\mathbb Z$, $\eta\ge0$, converges. This proves
$O_b(b^{5D/9})$ for the whole $D$-digit stratum.

Summing geometrically over $D\le1+\log_b X$ proves the theorem.
Finitely many small $D$ can be included in the constant.

## 4. Consequences and limits

For every real $\sigma>5/9$, summing over dyadic intervals gives
$$
 \sum_{\substack{n>Y\\ E_b(n)=n}} n^{-\sigma}
 \ll_{b,\sigma} Y^{5/9-\sigma}\qquad(Y\ge2).
$$
In particular the reciprocal sum converges, with tail $O_b(Y^{-4/9})$.
None of these upper bounds distinguishes an empty set from a finite
or infinite sparse one.

## 5. What can actually happen in other bases?

For one prime factor, the bases supporting a fixed point can be
classified exactly. A prime power $p^a$ is fixed in base $b$ iff
$
 a\ge3,\qquad p\mid a,\qquad b=p^{a-1}-a/p.
$
Indeed $p^a=p V(a)+a$ forces $p\mid a$ and $V(a)=p^{a-1}-a/p$.
For $a\ge7$ the latter value is at least $2^{a-1}-a/2>a^2$
by induction from 7. If $b\le a$ then $V(a)\le ba\le a^2$, impossible;
otherwise $V(a)=b$. For $a\le6$ the only $(a,p)$ with $p\mid a$ are
$(2,2),(3,3),(4,2),(5,5),(6,2),(6,3)$. The corresponding values
of $p^{a-1}-a/p$ are $1,8,6,624,29,241$. None can equal $V(a)$ for
$2\le b\le a$ (directly check the finite pairs); all but 1 exceed $a$.
Conversely the displayed conditions ensure $b>a$ and the concatenation
is $p b+a=p^a$. Thus there are infinitely many **bases** with at least
one example, e.g. $16=(24)_6$ and $27=(33)_8$. No prime power works
in base 10. This does not exhibit infinitely many examples in a
single fixed base.

The [earlier terminal equation](../README.md) is the one-variable
special case. The present argument does not use any finite search,
assumption on the Riemann hypothesis, model of prime randomness or
unproved conjecture. It is a proof draft, not an assertion of
priority, formal checking or external peer review.
