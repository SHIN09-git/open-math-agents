# Four-prime fixed points with a repeated penultimate prime: the high-exponent tail

## Statement

Continue the [four-prime theorem](../four-prime/proof.md) for
[OEIS A067599](https://oeis.org/A067599). Write a putative fixed point as
$n=p^a q^b r^c s^d$, with primes $p<q<r<s$ and positive exponents.
Let $e$ be the number of decimal digits of $s$.

**Computer-assisted consequence.** In addition to $d=1$, one has
$c\le6$. For $4\le c\le6$, the following are necessary:

| $c$ | Minimum allowed $e$ after the checks here | Prefix classes left |
|---:|---:|---:|
| 4 | 8,981,919 | 207 |
| 5 | 199,409,526 | 12 |
| 6 | 317,789,984 | 2 |

All bounds concern the **last prime**, not the digit length of the
full number. The widths on the boundary are **not** claimed to give
primes. No new assertion for $c=1,2,3$ is needed here.

The reduction to these 221 prefix classes holds at **all heights**.
The lower bounds on $e$ use a further finite list of proper divisors.
There is no claim that this is the most that can be removed.

## 1. Enumerating the prefixes

Put $M=p^a q^b r^c$, $m=M-10$, and let $J$ be the decimal
concatenation of $p,a,q,b,r,c$. The previous theorem and its §5 give
the exact terminal equation and necessary constraints

$$
ms=J10^{e+1}+1,\qquad
10J<m<100J,\qquad \gcd(m,10J)=1.
\tag{1}
$$

The previous theorem excludes $c\ge8$. In the remaining range
$4\le c\le7$ the same estimates give $3r^{c-1}<32\cdot10^6$,
in particular $r\le220$. Also $p,q,r\ne2,5$, $a\le32$, $b\le20$,
and each prime power $v^i$ obeys
$v^i<10^6 D(v)D(i)$, where $D(x)=10^{\mathrm{digits}(x)}$.
The verifier enumerates the ordered triples and these exponents,
applying the individual prime-power bound to $p^a$ and $q^b$ and
then the tests in (1). Exactly 3,531 prefixes enter the certificate.
The verifier independently regenerates this set, requires each entry
once, and rejects any missing or extra entry. This part relies on the
range proof in the [earlier note](../four-prime/proof.md), not on
any search cutoff for $s$.

## 2. Width certificates

Set $z=-(10J)^{-1}\bmod m$. We need $10^e\equiv z\bmod m$.
Each line of the [certificate](widths.txt) starts with
$p,a,q,b,r,c$ and has one of three endings.

- **P $u,d$**: $u>1$ divides $m$, $10^d\equiv1\bmod u$ and
  $z^d\not\equiv1\bmod u$. There is no logarithm.
- **C $u,d,v,f,w$**: $u,v>1$ divide $m$, $10^d\equiv1\bmod u$,
  $10^f\equiv1\bmod v$, and $w$ is a common divisor of $d,f$.
  A solution with $e\equiv i\bmod w$ would give both
  $10^{id/w}\equiv z^{d/w}\bmod u$ and
  $10^{if/w}\equiv z^{f/w}\bmod v$. The verifier checks that **no**
  $i=0,\ldots,w-1$ passes both tests. No assumption that these local
  periods are minimal or these moduli prime is used.
- **W $e_0,D$**: $10^{e_0}\equiv z\bmod m$ and $10^D\equiv1\bmod m$,
  but $10^{D/\ell}\not\equiv1\bmod m$ for every prime factor $\ell$ of
  $D$ (trial division). Hence all positive widths are
  $e=e_0+kD$, $k\ge0$, since here $10<e_0<D$. By (1) the integer
  quotient then has precisely $e$ digits and exceeds $r$. It may
  still be composite. Here $D$ denotes a period, not a digit scale.

As a short example, all $c=7$ possibilities reduce to two rows.
For $(3,1,11,1,13,7)$ the P obstruction is $u=3677977$, $d=408664$.
For $(7,1,11,1,13,7)$ the C obstruction has
$(u,d,v,f,w)=(19,18,3361,1680,6)$.
This excludes $c=7$ without evaluating any large terminal candidate.

The optional generator factors $m$ and uses local orders. Pairwise
incompatibility of projected exponents can yield C records. For the
W records it solves in the prime-power components of the order by
baby-step giant-step, combining the residues by CRT. The generator
and its factorization library are **not** needed to verify the data.

## 3. Whole progressions and initial widths

For $e=e_0+kD$, a divisor $u>1$ excludes the subprogression
$k\equiv j\bmod h$ whenever

$$
J10^{e_0+jD+1}+1\equiv0\pmod{m u},
\qquad
10^{hD}\equiv1\pmod{m u}.
\tag{2}
$$

Here $mu$ means the product $m\,u$. Both tests deliberately use the
**product** even if $u$ divides $m$; merely testing modulo $u$ in that
case would be invalid. Our divisors are below $2^{32}$ and $e_0>10$,
so all are proper. The verifier first tests $h=1$, then splits
even and odd $k$ using $h=2$, with divisors among primes up to 200.

| $c$ | P | C | W | All $k$ excluded, one divisor | All $k$ excluded, parity split | Left |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2515 | 414 | 465 | 256 | 2 | 207 |
| 5 | 74 | 10 | 26 | 14 | 0 | 12 |
| 6 | 19 | 3 | 3 | 1 | 0 | 2 |
| 7 | 1 | 1 | 0 | 0 | 0 | 0 |

For every W row, including rows already excluded, the verifier
enumerates all widths below the stated lower bound for its $c$.
[The 39 witnesses](factors.txt) are in the order $c,e,J,m,u$,
with direct divisibility checked by the first congruence of (2).
The counts with multiplicity are 8, 13 and 18 respectively.
For example at $c=4$, the first width 181,454 has divisor 1847;
at the next width 927,279, the divisor is 2,163,857,713.
No giant quotient needs to be printed or even constructed.

## 4. The $c=6$ branch in full

Only the following two families can survive. In each case $k\ge0$,
$e\ge317789984$, and $s=(J10^{e+1}+1)/m$ must be prime.

1. $(p,a,q,b,r,c)=(3,1,7,2,11,6)$,
   $J=3172116$, $m=260419457$,
   $e=246922427+260419456k$, with **$k\equiv1\bmod3$**.
2. $(p,a,q,b,r,c)=(3,1,11,2,13,6)$,
   $J=31112136$, $m=1752131657$,
   $e=5301220+18381692k$, with **$k\not\equiv0\bmod3$**.

For the first family (2) with $h=3$ excludes $j=0,2$ using $13,7$
respectively. For the second, $j=0$ is excluded by 13. Conversely
a prime quotient in either remaining family gives the required
four-prime fixed point by (1) and the previous theorem. This is a
reduction, not a proof that a prime occurs. It does not decide the
separate three-prime H1 question or unrestricted existence.
