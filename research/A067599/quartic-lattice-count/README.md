# Quartic tails: power saving through eight, endpoint through nine

[Proof draft](proof.md) for the fixed-base prime/exponent concatenation
problem. Starting from [the cubic note](../cubic-lattice-count/proof.md),
a congruence-lattice change of coordinates makes the leading
quartic large without introducing content. A determinant-method
auxiliary polynomial exploits this size; averaging over the possible
prefixes pays for elongated lattice boxes.

Two external inputs are stated where used:
[CCDN, Proposition 4.2.1](https://arxiv.org/pdf/1904.13109#page=17)
and [BCN, Theorem 2 (27)](https://arxiv.org/pdf/2302.04209#page=7).
This is not a decision of existence in base ten.

Standard Python 3 checks (tested on 3.12, assertions enabled):

```sh
sha256sum -c SHA256SUMS
python3 -B checks.py | diff -u report.json -
```

The tests check digit expansions, determinants and contents for
scrambled lattice bases, injectivity on small scaled cubes, width
inequalities and exact rational exponent margins. They are not
a proof of the analytic estimates.
