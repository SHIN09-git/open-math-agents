# OEIS A113010 research notes and Lean proofs

Let $D(n)$ be the number of decimal digits of a positive integer $n$ and let $S(n)$ be their sum. The question is whether $n=D(n)^{S(n)}$ has a solution besides $1$ and $32$. This collection excludes families of possible lengths and studies the candidate with $d=2\cdot10^{411}$ digits. That candidate remains open. [OEIS entry](https://oeis.org/A113010) · [Pinned upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/113010.lean)

## The candidate with $2\cdot10^{411}$ digits

The length and mod-9 tests leave one 409-digit exponent $s$ at this length. A fixed point of this length exists exactly when $S(2^s)=s$. The prime $p=30{,}970{,}851{,}100{,}151$ divides $s$. Proving $S(2^s)\not\equiv0\pmod p$ would exclude the candidate. [Candidate exponent and Lean proof](decimal-cores/Two411.lean) · [Full exponent in the search certificate](decimal-cores/decimal_core_certificates.json)

| Research note (Chinese) | Result |
| --- | --- |
| [The exponent and its digit sum](decimal-cores/411候选的数字和研究笔记.md) | Gives the prime factor certificate, the last 4,096 digits' sum, and the equivalence between $s\mid S(2^s)$ and $S(2^s)=s$. |
| [Carries in the prime-power expansion](decimal-cores/素数次幂的进位判据.md) | After removing both ends, $p\mid S(2^s)$ is equivalent to the sum $M$ of middle carries having residue $13{,}669{,}323{,}718{,}305$ modulo $p$. |
| [Middle carries and base-five remainders](decimal-cores/中段进位与五进制余数.md) | The actual carries into columns 4,097 through 32,768 sum to $506{,}240{,}800{,}238$ modulo $p$. Across the whole middle interval the lowest eight base-five digits of each remainder have weighted sum $24{,}290{,}874{,}223{,}849$ modulo $p$. |

The last two numbers describe overlapping parts of the calculation. The full residue of $M$ remains unknown. At 584 base-five digits two columns still have the same remainder. At 585 digits every middle column has a different remainder. [Middle-carry equivalence](decimal-cores/Two411MiddleLayers.lean) · [Repetition cutoff](decimal-cores/Two411MiddlePeriod.lean)

## Earlier results

- [Intervals around powers of ten](decimal-cores/研究笔记.md) proves an infinite family of gaps and identifies the two lengths immediately outside each gap that pass the length and mod-9 tests.
- [Endpoint digit sums](decimal-cores/端点研究笔记.md) excludes both endpoints of the first gap. All 147 lengths from 9,999,999,990 through 10,000,000,136 are excluded. [Endpoint certificates](decimal-cores/endpoint_certificates.json)
- [Sparsity in arbitrary windows](decimal-cores/无限区间研究笔记.md) shows that for $k\ge1$ and $a\ge10^k$, at most two lengths in the interval from $a$ through $a+k-1$ pass the digit-count test. If two pass, they are adjacent.
- [Trailing zeros and the denominator bound](decimal-cores/README.md) gives general bounds, checks 16,000 lengths of the form $u10^k$, and excludes the $6\cdot10^9$-digit candidate. Five lengths in that search retain a single candidate exponent each.

## Reproduction

From `decimal-cores/` run `python prime_carry_checks.py` and `python middle_five_checks.py` with standard Python 3. The second script verifies the 28,672-column slice digit by digit and recomputes the eight-digit weighted sum from both ends of the interval. [Prime-power checks](decimal-cores/prime_carry_checks.py) · [Middle-carry checks](decimal-cores/middle_five_checks.py)

The proofs use Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The earlier notes give the build order for the interval, endpoint and finite-search results and identify the large endpoint and suffix certificates that use `native_decide`. [Finite-search verification](decimal-cores/末尾零与公因数研究笔记.md) · [Endpoint verification](decimal-cores/端点研究笔记.md)

For the $2\cdot10^{411}$ follow-up, start in a Lake project with the finite-search dependencies already built as above. Put the Lean sources from `decimal-cores/` at its root and run the following in PowerShell. The three audit files print the axioms used by the principal theorems.

```powershell
$modules = @(
  'DecimalMatching', 'Two411', 'BinomialCarries', 'DecimalPowerPrefix',
  'Two411PrimeCarry', 'Two411PrimeMiddle', 'Two411RootBlocks', 'PowerMiddle',
  'FiveCycleSum', 'FivePowerLayers', 'Two411MiddleFive', 'Two411CycleNumbers',
  'Two411MiddlePeriod', 'Two411MiddleLayers'
)
foreach ($module in $modules) {
  lake env lean -o ".lake/build/lib/lean/$module.olean" "$module.lean"
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
foreach ($module in $modules) {
  lake env leanchecker --verbose $module
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
foreach ($audit in @('Two411Audit.lean', 'PrimeCarryAudit.lean', 'MiddleFiveAxioms.lean')) {
  lake env lean $audit
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
```
