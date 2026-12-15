# A067599 with five distinct prime factors: excluding terminal powers ≥ 3

Let $N=p^a q^b r^c s^d t^e$ with primes $p<q<r<s<t$ and positive
integer exponents. Let $J$ be the integer obtained by concatenating
$p,a,q,b,r,c,s,d,t,e$ in ordinary decimal, including unit exponents.
The computational claim below is **$N=J\Rightarrow e\le2$ at every height**.
It is not a finite digit cutoff for $N$.

## 1. Bound the search without assuming a height

Write $V(x)=10^{\operatorname{digits}(x)}$, so $x<V(x)\le10x$.
Set $P=V(p),Q=V(q),R=V(r),S=V(s),T=V(t)$ and
$B=V(b), C=V(c), D=V(d), E=V(e)$; $A=pV(a)+a$ is a **code**, not a scale.
For any $v\ge2,j\ge1$ we have $V(j)\le10j\le10v^{j-1}$ and
$V(v)V(j)/v^j\le100$. At equality $J=N$, the product of all five such
ratios exceeds 1, since $J$ is strictly less than the power of ten just
above it. Hence each factor obeys

$$v^j<10^8 V(v)V(j),\qquad v^{j-1}<10^{10}j.$$

In particular $j\le39$; $2^{39}>40\cdot10^{10}$ and the ratio
$2^{j-1}/j$ is increasing there. Also $t\ge11$ gives $e\le11$ by
$11^{11}>12\cdot10^{10}$. The sharper first inequality applies to
composite lower endpoints within a prescribed width too, since lowering
$v$ while keeping $V(v)$ fixed only weakens it.

Put $H=p^a t^e$. Keeping the exact leading code gives

$$H q^b r^c s^d < (A+1)Q B R C S D T E.$$

Consequently $H<(A+1)10^6TE$ and $t^e<11\cdot10^6 T E$, because
$A+1\le11p^a$ by $a+1\le p^a$ and $pV(a)\le10p^a$.
For $3\le e\le9$ this implies $t^2<1.1\cdot10^9$,
so $T\le10^5$, hence $t^3<11\cdot10^{12}<22240^3$.
For $10\le e\le11$ we have $t^9<11\cdot10^9<14^9$.
It suffices to enumerate $11\le t\le22239$; both programs use 22241
as a harmless inclusive ceiling.

## 2. Direct lift of the three middle primes

In `search.cpp`, enumerate prime $t,p$, and $e,a$ in these ranges,
requiring $p+3<t$ and the preceding strict tests. A fixed point has
$p=2$ exactly when $e$ is even; $p=5$ requires $5\mid e$. These filters
are optional. To avoid skipping the jump $V(9)\to V(10)$, the loop on
$a$ breaks early only at $H\ge(100p+40)10^6TE$.

For each $V(p)\le Q\le R\le S\le T$ put

$$\begin{aligned}
q_0&=\max(p+1,Q/10), &q_1&=\min(Q-1,t-3),\\
r_0&=\max(q_0+1,R/10), &r_1&=\min(R-1,t-2),\\
s_0&=\max(r_0+1,S/10), &s_1&=\min(S-1,t-1).
\end{aligned}$$

Discard empty intervals. With $L=(A+1)QRST E$ enumerate $1\le b,c,d\le39$
subject to $Hq_0^b r_0^c s_0^d < L B C D$.
A yet unchosen pair $v^j/V(j)$ can be bounded below by $v/10$.
For the current exponent the **break** test uses 100 in place of the
current scale, the **continue** test uses the true scale. The loop
computes the break tests by integer division before multiplying.

At fixed widths and exponents write

$$\begin{aligned}
J_0&=((((A Q B+b)R C+c)S D+d)T+t)E+e,\\
U&=D T E, \qquad W=(q B R+r) C S+s,\qquad J=J_0+U W .
\end{aligned}$$

We must have $UW\equiv-J_0\pmod H$. For $g=\gcd(U,H)$ this is
impossible unless $g\mid J_0$; otherwise there is one class modulo
$H/g$. The latter exceeds one since $t$ is a prime other than 2 and 5.
Enumerate every lift from $W(q_0,r_0,s_0)$ through $W(q_1,r_1,s_1)$.
Successive divisions by $CS$ and $BR$ recover the fields. Test the
widths, ordering and primality by a sieve, and divide $J/H$ successively
by the indicated primes, requiring zero remainders and final quotient 1.
This permits false positives until the last test but no false negatives.

## 3. Reverse check via the quotient

`audit.cpp` separately builds primes by trial division. It tabulates
$(v,j)$ using only the individual block bound in Section 1, retaining
nonprime lower endpoints as well. Its outer scan allows any $p<t$
and does not use the parity and last-digit filters to prune. It uses
looser simultaneous width bounds $\max(p+1,V/10)$ through $\min(V-1,t-1)$
for all three middle fields, and uses the same necessary size inequalities.

Instead of $W$, it enumerates **quotients** $z=J/H$. The interval comes
from the relaxed first and last encodings by ceiling and floor division.
The congruence is now $Hz\equiv J_0\pmod U$, giving one class modulo
$U/g$ when soluble. Decode $Hz$ by stripping decimal blocks, checking
exponents, widths, ordering and primality, and compute the middle product
to compare with $z$. Only after the comparison does it apply the two
optional outer filters for the common printed list. The total prime
candidate counts equal the printed list counts even without those filters.

## 4. Size audit and evidence

- All codes occupy at most 35 decimal digits. $H$ is below $2.3\cdot10^{18}$
  by Section 1, separating $e\le9$ and $e\ge10$; $U\le10^9$.
  $W<QBRCS\le10^{19}<2^{64}$. The summand fields use the same bound.
- Codes and guarded products use unsigned 128-bit arithmetic. The middle
  cutoff products are at most $(A+1)QRST E\cdot100^3<10^{36}$.
  The second implementation stops multiplying a product after it
  exceeds $z$; even the single overshoot is bounded by $zt\le zH=J$
  for its current candidate. Individual power tables stop when
  $v^j\ge10^8 V(v)\cdot100$. Intermediate guarded outer powers and
  their products also fit in 128 bits.
- The direct inverse uses signed 128-bit Euclidean coefficients with
  modulus below $2^{63}$, the reverse check signed 64-bit with modulus
  at most $10^9$. Both check their inverses. Counts are 64-bit.
- The ledgers have respectively 15,921,530 lifts and 16,832,043
  quotients. The same **three** ordered prime tuples survive,
  two at $e=3$ and one at $e=4$. Each fails even $q^b\mid J$:
  the nonzero remainders in lexicographic field order are 4, 263, 715.
  The products and codes appear in [report.json](report.json).

This is a finite computational proof after the reductions, not a formal
certificate. The two implementations share the analytical bounds; replaying
only the Python transcript comparison does not audit enumeration. The cases
$e=1,2$ are not decided here.
