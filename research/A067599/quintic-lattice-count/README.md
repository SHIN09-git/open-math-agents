# Quintic tails: a height-preserving section

[Proof draft](proof.md). Using the cubic and quartic notes, this
extends the power saving over the square root to at most ten
distinct prime factors, and inverse-square-root summability to
at most eleven. It does not settle existence in base ten.

A pencil of bounded three-dimensional sections keeps at least
99% of the logarithmic size of the leading form, up to an additive
constant. Irreducibility follows from comparisons of homogeneous
parts on every translate. Parabolic conics are impossible through
positive points, and the other conics admit an elementary norm
count. The only quantitative determinant results used are
[CCDN, Proposition 4.2.1](https://arxiv.org/pdf/1904.13109#page=17)
and [BCN, Theorem 2 (27)](https://arxiv.org/pdf/2302.04209#page=7).

Finite checks using standard Python 3 (tested on 3.12, assertions
enabled):

```sh
sha256sum -c SHA256SUMS
python3 -B checks.py | diff -u report.json -
```

These test digit expansions, sample pencils of 205 directions,
the common-minor and pairwise-gcd steps, conic norm identities
and unit quotients, width inequalities and rational exponent
margins. They neither certify the argument nor replace the cited
theorems.
