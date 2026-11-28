# A 68-point construction and restrictions on a 69-point set in [1,117]

Let r₅(N) be the maximum size of a subset of {1,…,N} containing no five-term arithmetic progression with positive common difference. This note leaves two possible values for r₅(117), **68 and 69**. It gives a verified 68-point set containing 1, 2, 116 and 117. For a hypothetical 69-point set, it bounds the overlap with a specific published 68-point set and rules out six points in either endpoint residue class modulo five. [Full research note in Chinese](NOTE.zh.md) · [Machine-readable results and point lists](results.json)

## The 68-point set

```text
1 2 3 4 6 7 8 9 11 12 13 14 16 17 18 19
27 28 29 31 32 33 34 36 37 38 39 41 42 43 44 51 52 54
63 64 65 66 68 69 70 71 77 78 79 81 82 83 84 86
92 94 95 97 98 101 103 105 106 107 108 110 111 112 113 115 116 117
```

Write W for MacChan1203’s 68-point set in [1,116]. The displayed set meets W in exactly 53 points. Its counts in residues 0, 1, 2, 3, 4 modulo five are (6,16,16,16,14). Lean checks these counts, the four endpoints, progression-freeness and the lower bound in the formal-conjectures definition of r₅. A separate program tested all 1,653 five-term progressions. [Lean construction](FiveAP117.lean) · [MacChan1203’s original W](https://github.com/MacChan1203/open-math-agents/blob/90e81c96fdb8fabf0a42d25edca3383c9ceac410/research/erdos142/Erdos142Finite.lean)

## Restrictions on a 69-point set S

The published value r₅(115) = 67 forces all four endpoints. Each of [1,115] and [3,117] contains at most 67 points, so S needs the two points outside each interval. The Lean theorem `remaining_values` takes r₅(115) ≤ 67 as its explicit hypothesis. [Published table](https://oeis.org/A003004/b003004.txt) · [Lean proof](FiveAP117Bounds.lean)

| Bound on the size of S ∩ W | Hypotheses and verification |
|---|---|
| At most **57** | Given the four endpoints, Lean excludes deleting 0 through 10 points of W and adding one more point than was deleted. [Lean proof](FiveAP117Overlap.lean) |
| At most **55** | W contains just three multiples of five. A 69-point set has at least six by HBreitkreutz’s published residue-class result. With six multiples as an explicit hypothesis, Lean excludes deletions of size 11 and 12. A separate deletion-first program also completed the size-12 case. [Lean proof](FiveAP117Sparse.lean) · [HBreitkreutz’s computation](https://github.com/HBreitkreutz/open-math-agents/tree/21a724b79453d7f70447e70b5d46f73fdf75b5f3/research/erdos142/five-fibres) |
| At most **54** | With the same necessary condition, a complete C++ search excludes 13 deletions. It partitions the 1,140 possible triples of smallest newly added multiples of five into six groups of 190. Each group returned zero. Replaying 12 deletions with the same partition recovered the unpartitioned node counts. The separate Lean attempt for 13 deletions timed out. [Source patches, inputs and run logs](search-replay.zip) |

Each residue class already needs at least six points by HBreitkreutz’s result. **Residues 1 and 2 each need at least seven.** When residue 1 has six, just ten profiles for the other four class sizes can sum to 69. Exhausting all ten gives at most four available sites for the required six. Reflection about 59 takes residue 1 to residue 2 and preserves all four endpoints. Lean proves the one-class upper bounds 16 and 17 on lengths 23 and 24. The cross-class enumeration is in C++. All 39 completed profiles, including those ten, were replayed from the pinned source and patch. [Local Lean bounds](FiveAP117Fibres.lean) · [C++ patch](five_fibres.patch) · [Counts](results.json)

sturdy4days previously obtained overlap at most 55 for a different 68-point seed using addition-first and deletion-first searches. That seed shares 41 points with W. We adapted both programs to MacChan1203’s W, the forced endpoints and the new multiples of five. The 54 bound above concerns W. [sturdy4days’s original search](https://github.com/sturdy4days/open-math-agents/blob/a64df5ad14a923865458a110994b0c56d60e6402/research/Erdos142/exchanges/Exchanges.md)

Four time-limited global solver runs returned `UNKNOWN`. The best one-conflict 69-point example still contains (25,46,67,88,109). The exact value r₅(117) remains undetermined by these results.

## Reproduction

Run `python check_117.py` to check the point lists, all 1,653 progressions and the completeness of the recorded profile and exchange partitions. Run `python3 check_117.py --replay-fibres --jobs 3` with Git and a C++20 compiler to rebuild and repeat the exhaustive residue-class runs. The archive includes the five Lean sources, the audit logs and `REPLAY.md` with commands for the exchange searches and the global models. [Checker](check_117.py) · [Complete reproduction archive](search-replay.zip)

The five modules were compiled and replayed with Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The concrete 68-point witness uses kernel computation. The overlap proofs use Lean’s native LRAT checker. Build instructions are in the full note. [Lean build commands](NOTE.zh.md#复核)
