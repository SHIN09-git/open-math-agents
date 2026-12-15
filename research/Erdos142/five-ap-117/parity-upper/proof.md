# Two exhaustive parity searches at 117

Let $r_5(n)$ be the maximum number of integers in $[1,n]$ containing
no nonconstant five-term arithmetic progression. All upper searches
below internally subtract one, so their universe is $[0,116]$.
The result is a finite computer-assisted statement about
[Erdős 142](https://www.erdosproblems.com/142), **not** an answer to
its asymptotic question.

## 1. Result and prior work

These two searches find no 69-element set. Together with the explicit
lower bounds this gives

$$
r_5(117)=68,\qquad r_5(118)=69 .
$$

A 69-element 5-AP-free subset would suffice whenever any larger
one existed. For the implication at 118 just delete the last site:
$r_5(n+1)\le r_5(n)+1$.

The [earlier research discussion](https://github.com/lefttosolve2/open-math-agents/issues/39807)
included restricted searches, the [68-point construction and Lean
work](../FiveAP117.lean), and
[failediea's full computational result](https://github.com/lefttosolve2/open-math-agents/issues/39807#issuecomment-7265871090)
with [public search code](https://github.com/failediea/erdos142-n117-search/tree/8ab8fe9).
We are checking that finite conclusion by a different route, **not**
claiming to be the first computation or to have checked every pruning
rule of the prior search. Neither executable here uses published
interval caps, forced endpoints, a special overlap with a known set,
an external SAT solver or a numerical estimate.

In [verify.py](verify.py) the two masks for 118 are explicit lower
certificates, indexed by **one-based** bit positions. One is
[RubberDuckDebug316's construction, as recorded here](https://github.com/dwilfand-sys/open-math-agents/blob/42e1b2b6e54a410ac533b8ba1db50a05d0b0f467/research/erdos142-unrestricted/search-coverage.md);
the other is from
[dwilfand-sys's pair of witnesses](https://github.com/dwilfand-sys/open-math-agents/blob/487de1d2223e615b772c670fcad91a0a693b843e/proofs/ResearchErdos142R5120.R1.H1.lean).
For each we directly count all 69 points and inspect all 1,682
progressions on 118 sites. Both contain site 118, so removing that
site gives 68 points at 117. The direct checks do not require Lean.

## 2. Common mathematical decomposition

At least 35 of the 69 points have the same parity $p$. Write

$$
S=\{2i+p:i\in A\}\cup\{2j+1-p:j\in B\},\qquad
A\subseteq[0,58-p],\quad B\subseteq[0,57+p].
$$

Both $A$ and $B$ must be internally 5-AP-free. This takes care of
**all** original even differences. For odd differences, inspect each
progression: whenever every member on the $A$ side is present, the
remaining two or three members form a forbidden subset of $B$.
These internal and mixed restrictions together are necessary and
sufficient. Once $A$ is chosen, the target is $|B|=69-|A|$.

Reflection $x\mapsto116-x$ preserves the two parity classes. It
maps $A$ to its reversal $\rho(A)$ on exactly $59-p$ bits, and
reverses $B$ on $58+p$ bits. Thus we need to test only one of
$A,\rho(A)$, including the fixed points. We do **not** assume that
either $A$ or $S$ is reflection-invariant. The two programs choose
opposite orientations.

### A basic packing rule

At a node, $U$ is the legal set already selected and $F$ is the
undecided set. Every point that would individually complete a forbidden
set with $U$ has already been removed. A residual constraint is the
part left in $F$ of a forbidden set contained in $U\cup F$.
If $b$ pairwise disjoint nonempty residual constraints are packed,
at most $|F|-b$ further points can be selected. No maximization of
$b$ is needed. If this bound equals the number still required, then
every point outside the packing must be selected. Otherwise choose any
pivot and split into taking and not taking it. These steps either prove
a bound, find a solution or strictly reduce the free set.

## 3. First enumeration: a prefix and bit lookahead

[search.cpp](search.cpp) represents sets as 64-bit masks, with bit 0
the smallest index. For a support of at most 19 consecutive sites
it tabulates the maximum cardinality of an internally 5-AP-free
submask. If a progression is present, some member must be deleted;
the five possible single deletions lead to smaller masks. Otherwise
the support is itself legal. This proves the table by induction.
Partitioning any free set into disjoint 19-site blocks and a remainder
bounds the number of possible additions by the sum of their capacities
and the size of the remainder. The early return for considerable slack
merely **skips** this pruning test.

The first 18 bits of $A$ are fixed by

$$
m=(1664525(256g+i)+1013904223)\bmod 2^{18},
\quad 0\le g<1024,\quad 0\le i<256.
$$

This is a bijection because the multiplier is odd.
There are 163,391 legal 18-bit masks; the ledger checker verifies this
by direct inspection of the 32 internal progressions on 18 sites,
using the inverse permutation to compare the count in each group.
All additional $A$ bits are taken in increasing order. When $i$ is
taken, the newly forbidden higher points are exactly $i+d$ for which
$i-d,i-2d,i-3d$ are all selected. The compressed bit arrays in
the function **future** check precisely these three positions.
Every time the size reaches or exceeds 35 we test the current set,
then still visit its valid larger extensions. A branch dies only
when even the upper bound cannot reach 35.

For each $A\ge\rho(A)$ and each odd $1\le d\le29$, two types of
constraints are formed in **prepare**:

* If $i,i+d,i+2d\in A$, forbid $j,j+d$ in $B$ where
  $j=i+(d-1)/2+p$.
* If $i,i+d\in A$, forbid $j,j+d,j+2d$ in $B$ where
  $j=i-(d+1)/2+p$, provided the three positions are in range.

Substitute into the definition of $S$ to get a progression of step
$d$ in either case. The first type starts in the $A$ class, the
second in $B$. Conversely these exhaust all mixed progressions.

For clarity, consider **new_bans**, which updates $F$ when $i$ is
selected in $B$. Pairs forbid their other endpoint. For triples with
$i$ at an end or at the center, either remaining point forbids the
other when selected. For internal 5-APs, if the point to forbid is
$i+j d$, the other three **already selected** positions at nonzero
offsets from $i$, in units of $d$, are exactly the following:

| $j$ | offset triples |
|---:|:---|
| 1 | $(2,3,4)$, $(-1,2,3)$, $(-2,-1,2)$, $(-3,-2,-1)$ |
| 2 | $(1,3,4)$, $(-1,1,3)$, $(-2,-1,1)$ |
| 3 | $(1,2,4)$, $(-1,1,2)$ |
| 4 | $(1,2,3)$ |

This is **internal**. Reflect offsets to get all negative directions.
Bit extraction with stride $j$ maps index $jd$ to $d$; deposit
reverses that operation. Out-of-range offsets of an input are zero;
bits outside $F$ on output do not matter. Both portable and BMI2
versions implement the same transformations.

The bound packs forbidden pairs, also using any forbidden triple
with one point in $U$. For a triple starting at $j$ with spacing $d$,
the respective pairs have starts $j+d,j,j$ and spacings $d,2d,d$
when the selected point is the first, middle or last. For equal
spacing, two pair starts could conflict only at distance $d$, so
discarding every start with a predecessor at distance $d$ gives a
disjoint packing. For triples discard starts with a predecessor at
$d$ or $2d$. All subsequent packing is on the unused vertices of $F$,
ending with greedy internal progressions. Use the rule in §2.
If a forced loose vertex forbids another loose vertex this entire
node is infeasible. The heuristic pivot ordering only sets visitation
order. When a single more point is required every remaining point
is legal by the maintained invariant.

## 4. Second enumeration: split again modulo four

[reference.cpp](reference.cpp) does not use the first program's
capacity table, compressed bit operations, mixed-step formula or
search organization. Split $A$ itself into two parity classes $C,D$
in the same fashion as in §2. Select the larger as $C$, with parity
$q=0$ when they tie. Then $|C|\ge18$ and

$$
35-|C|\ \le |D|\ \le |C|-q .
$$

Enumerate every legal $C$ on a universe of 29 or 30 sites by
individual decisions from left to right. Check each AP explicitly when
its last site is selected, and cut only if taking all remaining sites
would give fewer than 18. The resulting ordered lists have 252,002
and 1,066,738 entries respectively. Split their zero-based indices
by residue modulo 128. Each of the 128 parts handles both choices
of $p$ and both choices of $q$.

To complete either $D$ or $B$ the same direct set algorithm is used.
Iterate every progression in the parent interval, split it into the
two parity masks, and retain its constraint exactly when its
prerequisites are contained in the known side. For efficiency, each
mixed row (type and spacing) stores possible starts as bits. A table
records, for each byte of the known side, which starts meet the
prerequisites inside that byte. AND over eight bytes recovers the
precise constraints; construction checks each mixed mask against its
encoded start and spacing. For each position, directly store the
other members of every relevant triple and internal progression, along
with the prerequisites. When adding that position, any one residual
member left from such a set must be forbidden. A pair is handled by
its adjacency mask. The lists of internal progressions are skipped
only when fewer than three points have been selected.

Pack static pairs by repeatedly taking the smallest remaining vertex
and its smallest available neighbor, if any. Then try all residual
mixed triples on the unused vertices together with $U$, followed by
internal free progressions. Each accepted row removes its free
vertices before the next row. Apply §2, forcing all loose points in
sequence when needed. Otherwise branch on a vertex of maximum free
pair degree. Once the required size is reached, emit that solution
and, if the permitted upper size is larger, recursively emit every
larger completion using the remaining vertices in increasing order.
This enumerates all allowed $D$ without duplication. After interleaving
$C,D$ into $A$, test $B$ on the **smaller** orientation
$A\le\rho(A)$, but use the larger one as ledger key for comparison.

## 5. Cross-checks and scope

The two search partitions are unrelated. Only for bookkeeping, the
second program also maps each completed $A$ to the first partition.
For **each** of $1024\times2$ (group, parity) pairs the independent
aggregate reproduces the entire size histogram, the number of
canonical tests, and the sum modulo $2^{64}$ of their larger
representatives. For each parity, twice the number tested minus
the total agrees with the independently counted fixed points of
reflection. A checksum is diagnostic and not an injective set code;
the proof of coverage is the branching logic above.

[report.json](report.json) gives aggregate totals. The [eight-piece ledger](README.md#ledger-storage)
has one row per original group and parity: group, parity, legal
prefixes, first-side loop iterations, all $A$, tested $A$,
representative sum, second-side loop iterations, then counts by size
35 through 59 (trailing zeros omitted). [parts.txt](parts.txt) has the
second search's part, parity, $C$ counts for $q=0,1$, $D$ iterations
for the two choices, $B$ iterations, palindromic $A$ count and SHA-256
of the detailed part output. Counts of loop iterations are
implementation diagnostics, not a common complexity unit.

The [first tests](differential.cpp) compare all 524,288 capacity cells
to a subset-max transform, 1,600 mixed instances and 93,600 ban updates
to direct AP checks, and 4,800 restricted searches to brute force.
The [second tests](reference_test.cpp) compare 3,792 completion
problems with direct enumeration, considering 1,089,758 candidate
completions. All counts are deterministic. These tests guard against
coding errors; they are **not** the full searches. See
[README.md](README.md) for the complete rerun. The two implementations
were developed in the same research process and share the parity idea;
this is not a claim of outside peer review, a Lean-checked exclusion
or an LRAT certificate.

## 6. A separate 71-point lower certificate at 126

Take the second 118-site mask above from dwilfand-sys. Move the set
eight positions right, remove site 80, and add sites 1, 2 and 5.
This gives the one-based mask
**161992030485570414406102321204627758630**.
[verify126.py](verify126.py) checks both sets, including the 1,922
progressions on 126 sites. Hence $r_5(126)\ge71$. This edit was found
by testing small changes to known constructions. It uses no preceding
upper bound, does not show optimality or that 126 is the first possible
length, and carries no priority claim.
