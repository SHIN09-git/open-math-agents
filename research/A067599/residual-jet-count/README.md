# Local determinant plus a finite jet test

[Proof draft](proof.md) for an auxiliary lemma in four variables.
For a fixed-degree, polynomial-height threefold, replace a
degree-`D` auxiliary by one of degree at most `2D`. The part in
high-degree surface components costs at most

`H^epsilon (D^3 H^(1/3) + D^5)`

up to a fixed implicit factor, subject to the polynomial-map
exclusion in the statement. For example both powers beat `H`
when `D <= H^0.19` and epsilon is sufficiently small. The
low-degree components are explicitly **not** included.

For background on the determinant method see
[Salberger](https://doi.org/10.1112/plms.12508).
Here the local determinant estimate is derived directly. The
curve input and the factoriality of regular local rings are
referenced in the proof. This is not an unconditional numerical
claim about a particular concatenation sequence.

Run the arithmetic diagnostics with standard Python 3 (tested on
3.12, assertions enabled):

```sh
sha256sum -c SHA256SUMS
python3 -B checks.py | diff -u report.json -
```

The script checks sample graph jets, local determinant valuations,
orders of products of curves meeting a class, rank margins and
sufficient orders for the jet construction. The graph examples
have lines: they exercise local identities, not the global
hypothesis. The sufficient orders are deliberately loose and
large. The analytic estimate is asymptotic, not an efficient
algorithm or a formally certified theorem.
