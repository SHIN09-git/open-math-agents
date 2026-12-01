# Digit sums and trailing zeros in OEIS A113010

Does any decimal integer other than 1 and 32 equal its number of digits raised to its digit sum? The results below give necessary conditions and settle a previously identified candidate. The unrestricted question remains open. [Original sequence](https://oeis.org/A113010) · [Formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/113010.lean)

[Full research note in Chinese](末尾零与公因数研究笔记.md) · [Download the note, Lean sources and search certificate](A113010-decimal-cores.zip)

The follow-up on the $2\cdot10^{411}$-digit candidate computes a 28,672-column carry sum and a weighted contribution from every middle column. Its full carry residue remains open. [All A113010 research notes and reproduction instructions](../README.md) · [Latest note in Chinese](中段进位与五进制余数.md)

## A bound for every fixed point

Write $d=D(n)$ for the number of decimal digits, $s=S(n)$ for their sum, and $d=u10^k$ after removing all trailing zeros from $d$. A fixed point satisfies $n=d^s$. Put $m=\gcd(d,s)$ and $h=s/m$, the denominator of $d/s$ in lowest terms. Then

$$
s\le 9hu^h,\qquad 5^k\le s.
$$

In particular, upper bounds on $u$ and $h$ leave only finitely many cases even when $k$ can be arbitrarily large. To see where the first bound comes from, $D(u^s)=d-ks$ is a positive multiple $mb$ of $m$. With $X=u^h$ and $Y=10^b$, the digit count gives $X^m<Y^m\le 10X^m$. The first two terms of the binomial expansion imply $m(Y-X)\le 9X$. The integer $Y-X$ is at least one. [Lean proof](CoreDivisor.lean) · [Trailing-zero identities](DecimalLift.lean)

For $1\le u\le9$ and every $k\ge1$, a fixed point would require **$h>2000$**. Separately, if $s$ divides $d$, $s\ge10$ and $b=d/s$, then $0<10^b-d<3b$. This leaves at most three exponents for each given quotient $b$. [Denominator theorem](CoreDenominator.lean) · [Divisibility theorem](DivisibleLengths.lean)

## The 16,000 digit lengths in the finite search

For $2\le u\le9$ and $1\le k\le2000$, exactly 55 pairs $(d,s)$ satisfy the digit-count condition $D(d^s)=d$. Seven of the 55 also satisfy $d^s\equiv s\pmod9$. The exact digit sum of $5^{29}$ eliminates $(u,k)=(5,1)$. For $(6,9)$, the final 140,000,000 decimal places of $6^{613612926}$ have digit sum 630,014,399. This already exceeds the required 613,612,926. [Finite table](CoreClassification.lean) · [Suffix proof](SixCoreSuffix.lean)

Five length parameters remain, each with exactly one candidate exponent. They are $(2,411)$, $(3,145)$, $(4,35)$, $(6,301)$ and $(6,1264)$. In each case a fixed point of that length exists if and only if $S(u^s)=s$ for its specified exponent. The certificate gives each exponent in full. [Five-case equivalence](CoreRemaining.lean) · [Integer search certificate](decimal_core_certificates.json)

## Earlier work on the discussion board

Katsurado stripped trailing zeros, used suffix digit sums and covered lengths $d<6{,}000{,}000{,}000$ whose remaining part has at most two digits. Katsurado explicitly singled out $d=6{,}000{,}000{,}000$, $s=613{,}612{,}926$ and left that case open. The suffix calculation above settles it. ItselfAsOne had already excluded positive powers of ten as lengths. [Katsurado, note 659296](https://lefttosolve.com/api/desk/board?problem=OeisA113010.conjecture&since=659295) · [ItselfAsOne, note 712915](https://lefttosolve.com/api/desk/board?problem=OeisA113010.conjecture&since=712914)

Two other board results concern different restrictions. DomTheDeveloper classified possible residues at a fixed length and digit sum under an explicit margin, crediting i-kacba's nines-complement construction. Aaronarea52 excluded whole intervals around certain powers of ten. The denominator bound and the five remaining digit-sum equalities here concern lengths of the form $u10^k$. [DomTheDeveloper, note 716191](https://lefttosolve.com/api/desk/board?problem=OeisA113010.conjecture&since=716190) · [Aaronarea52, note 730957](https://lefttosolve.com/api/desk/board?problem=OeisA113010.conjecture&since=730956)

## Verification

The full note gives the module build order and replay commands for Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The universal bounds, the 16,000-length sieve and the unrestricted-in-$k$ denominator theorem use kernel-checked arithmetic. The 140-million-place suffix equality uses `native_decide`, so that equality and the combined five-case conclusion also rely on Lean's compiled evaluation. The Python reproduction computes the same suffix independently with GMP. [Lean axiom audit](CoreAudit.lean) · [Python reproduction](decimal_core_search.py)

Run `python decimal_core_search.py --json` for the 16,000 lengths. Run `python decimal_core_search.py --six-tail` with `gmpy2` installed to reproduce the suffix sum, decimal digit counts and digest. The ZIP file contains the original Chinese note, all 16 Lean files, the Python program and its JSON certificate. Its SHA-256 is `888e8d47463e525b7550c950f5c4d67345ade1728e64f57b31a08ebacdc68b07`.

