# A067599, five distinct primes: the repeated middle case at terminal exponent two

Keep the definitions and scales of the [five-prime calculation](../five-prime/proof.md).
We prove by finite computation that if the last prime/exponent pair
is $t,2$ and $N=J$, then

$$N=2^a q r s t^2,\qquad 2\le a\le39,\qquad 2<q<r<s<t.$$

In particular the three *intermediate* primes must all be singletons.
This statement makes no decision about whether that residual shape
occurs. We do not assume an upper bound on the length of $N$.

## 1. Bounds that use a second repetition

The encoding ends in 2. Thus $p=2$ and no prime can be 5. The final
two digits give $J\equiv10t+2\equiv0\pmod4$, so $a\ge2$.
Every exponent is at most 39 by the block bound from the previous note.
For $A=2V(a)+a$ one has $(A+1)/2^a\le23/4$:
check $a=2$ and decrease through $a=9$, then start at $211/1024$
for $a=10$ and decrease again.

Assume $b,c,d$ are not all one. If the repeated prime is $x$ with
exponent $f\ge2$, its block ratio satisfies

$$
\frac{V(x)V(f)}{x^f}\le\frac{100}{x},\qquad
\frac{V(x)V(f)}{x^f}\le\frac{100}{9}.
$$

Indeed $V(f)\le10x^{f-2}$ (separate $f=2$ and use $f\le3^{f-2}$
for $f\ge3$). For $3\le x\le9$ use $V(x)=10$ to get $100/x^2$;
for $x\ge10$ the first bound suffices. The two other middle block
ratios are at most 100. Comparing with the code upper endpoint gives

$$
2^a t^2 x < (A+1)10^7T,\qquad
9t^2<57\,500\,000\,T.
$$

Since $T\le10t$, this forces $T\le10^8$, hence $t\le25\,276\,251$.
Also $q\le x<t$ and $xt<575\,000\,000$ imply $x\le23\,979$.
In particular we can enumerate $q$ first and still keep a small range.

For the remaining outer search use

$$
H=2^a q^b t^2,\qquad K=(A Q+q) B+b,\qquad
H r^c s^d<(K+1)R C S D T\cdot10.
$$

Therefore $H<(K+1)10^5T$, strengthened to
$H(q+1)<(K+1)10^5 T$ if $b=1$ because then $x\ge q+1$.
Moreover if $j$ is the width of $t$, the code has
$J\equiv10t+2\pmod{100T}$. Write $v=\nu_2(10t+2)$.
If $v<j+2$ necessarily $a=v$; otherwise it suffices to retain
$a\ge j+2$.

## 2. Two exhaustive checks

The first program sieves all prime $t$ and selects $a,q,b$.
The second pre-buckets odd primes $t$ by their eligible $a$ and
digit width; it loops over $q$ before visiting those buckets. In each
program the cut on $b$ uses the uniform bound
$K+1\le(A Q+q)100+40$ when breaking, not the current digit scale.
For $R,S$ ranging over powers of ten with $Q\le R\le S\le T$ let

$$
r_0=\max(q+1,R/10),\quad r_1=\min(t-2,R-1),\quad
s_0=\max(r_0+1,S/10),\quad s_1=\min(t-1,S-1).
$$

The lower-end size test is $H r_0^c s_0^d<(K+1)R C S D T\cdot10$.
When $b=1$ also $r_0\le23\,979$. The first program chooses $c$ before
$d$, the second the reverse. For partial choices use
$v^f/V(f)\ge v/10$ for a missing exponent and the cap 100
on the current scale when breaking the loop. All break tests use
integer division before raising a running product.

Write

$$
J_0=(((K R C+c)S D+d)T+t)\cdot10+2,\quad
U=10T D,\quad W=r C S+s,\quad J=J_0+UW .
$$

The two programs require $g=\gcd(H,U)$ to divide $J_0$.

1. [square.cpp](square.cpp) enumerates the integer quotient $z=J/H$.
   It solves $Hz\equiv J_0\pmod U$, one class modulo $U/g$, from
   the first to the last encoding endpoint by ceiling and floor
   division. It decodes $W=(Hz-J_0)/U$, tests fields and primality,
   and divides $z$ by the prime powers.
2. [reverse.cpp](reverse.cpp) instead solves $UW\equiv-J_0\pmod H$,
   a single class modulo $H/g$. It deliberately enumerates the wider
   interval $0\le W<R C S$, then decodes $r,s$ by division by $CS$,
   checks ordering, widths and primality (a separate odd-only sieve),
   and **multiplies** the middle prime powers to compare with $J/H$.

Both require $b,c,d$ not all one. Each reports every ordered prime
tuple surviving the outer divisibility and field constraints, not
only any equality. Masks give weights $4,2,1$ to repetition of $q,r,s$.
The exact sorted lists in the two transcripts agree; equality of
modular sums alone would not establish that.

## 3. Arithmetic and limits

$Q\le10^5$ and $R,S,T\le10^8$; all exponent scales are at most 100.
Codes and the full upper cap are at most
$240\cdot10^7\cdot10^{10}\cdot10^{10}\cdot10^9=2.4\cdot10^{38}$,
which is below $2^{128}$. The sum in the ceiling division has extra
headroom since $H<(K+1)10^5T\le2.4\cdot10^{22}$. Even the
one-step overshoot in the outer $b$ loop is bounded by this latter
uniform cap times $23\,979$. The reverse run explicitly aborts if
a retained $H$ is at least $2^{63}$; this did not occur. Its guarded
multiplication overshoots $J/H$ by at most one factor smaller than $H$.
$W<R C S\le10^{18}$, $U\le10^{11}$; the Euclidean routines use
signed 128-bit coefficients and check the inverses. Diagnostic sums
are explicitly modulo $2^{64}$.

[verify.py](verify.py) checks the two saved lists with arbitrary
precision, independently tests primality by trial division, reassembles
each code, and checks divisibility and inequality. [report.json](report.json)
summarizes the result. Replaying only these checks is not a proof of
coverage; rerun **both** enumerators. This is a computation using
two methods in the same investigation, not external peer review or Lean.
