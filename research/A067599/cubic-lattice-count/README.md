# Seven distinct primes at the inverse-square-root endpoint

[Proof draft](proof.md): keeping the congruence modulo the known
prefix reduces the last three free prime slots to a lattice box.
Slicing the corresponding cubic surface makes a uniform plane-curve
bound useful even for very unequal side lengths. This gives a
strict saving on the square-root exponent for up to six distinct
primes and convergence of the inverse-square-root sum for up to
seven. No resolution of existence in base ten is claimed.

Reproduce the finite checks with standard Python 3 (tested on 3.12;
do not disable assertions):

```sh
sha256sum -c SHA256SUMS
python3 -B checks.py | diff -u report.json -
```

The script checks code expansions, injectivity in small lattice
boxes, every choice of coordinate on synthetic positive points,
and the inequalities for ordered widths and box lengths. It plants
points by choosing the constant on the right side; these are **not**
claimed to be fixed points. Neither the analytic argument nor
Pila's cited theorem is certified by these checks.
