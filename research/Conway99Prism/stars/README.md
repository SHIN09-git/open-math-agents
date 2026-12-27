# Excluding an 18-rung prism in the Conway 99-graph problem

**Theorem.** Let $\Gamma$ be a strongly regular graph with parameters $(99,14,1,2)$. For any triangle $T$, the 36 vertices outside $T$ adjacent to a vertex of $T$ cannot induce $C_{18}\square K_2$.

[中文证明](README.zh.md) · [Reproduction](#reproduction) · [Per-centre counts](results.csv) · [Earlier work](../README.md)

This is a computer-assisted exclusion of a local configuration. It leaves open the [existence of a Conway graph](https://lefttosolve.com/p/Conway99Graph.conway99Graph). No invariance of a completion is assumed. An independent result on [triangle pairs](../../Conway99Crossings/README.md) applies without the prism hypothesis.

The in-phase colouring was excluded by @willspag in [desk note #77539](https://lefttosolve.com/api/desk/board?problem=Conway99Graph.conway99Graph&since=77538). We supply a short, separate finite check. Earlier [seven-column](../README.md) and [projection](../B-projection-first.md) arguments in this repository left two colourings open. Here we exclude both by fixing one far vertex and enumerating its eight far neighbours. A rank bound and an arithmetic restriction on maximal minors make the local enumeration enough.

## 1. The three colourings

Let $P$ be the adjacency matrix of the hypothesized prism. Write its vertices as $i+18s$, with column $i$ modulo 18 and rail $s=0,1$. Vertices are adjacent along each rail and across each rung. Use **near** for these 36 vertices and **far** for the other 60 vertices outside $T$.

Every edge belongs to exactly one triangle. Each near vertex therefore sees just one point of $T$, its colour. There are twelve vertices of each colour. For a near vertex $v$, the edge to its own colour has one common neighbour. With either of the other two points of $T$, the vertex $v$ has two common neighbours, one of them on $T$. Consequently the three prism neighbours of $v$ have different colours. A far vertex has two neighbours of each colour and eight far neighbours.

Knowing the colours on two successive columns forces the next column. At the middle vertex on either rail, the preceding colour and the colour across the rung must be distinct, and the next colour is the third one. Trying the $3^4$ starting assignments and closing the cycle gives 36 labelled colourings. Up to interchanging rails, translating or reflecting columns and renaming colours, the representatives are as follows. Each string in the table is repeated three times.

| Case | Rail 0 | Rail 1 |
| --- | --- | --- |
| In phase | 012012 | 012012 |
| A | 001122 | 122001 |
| B | 001221 | 221001 |

Write $S_x$ for the six near neighbours of a far vertex $x$, and $r_x$ for their indicator vector. For distinct near vertices $i,j$ the required number of far common neighbours is

$$
Q_{ij}=2-P_{ij}-[c_i=c_j]-(P^2)_{ij}. \tag{1}
$$

A six-set cannot contain a pair of zero quota. Also

$$
m_x=2\mathbf1-(I+P)r_x\ \ge 0,\qquad
\sum_{y\sim x,\ y\ \mathrm{far}}r_y=m_x. \tag{2}
$$

Indeed $(Pr_x)_i$ counts the near common neighbours of $x,i$. Thus the near graph inside $S_x$ has maximum degree one. Write $h_x$ for its edge count. Equation (1), summed on prism edges, gives $\sum_x h_x=36$.

**In phase.** Each rung has quota zero, so a far vertex uses six different columns. Weight an unordered pair by the cyclic distance of its columns.

| Distance | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Weight | 7 | 4 | 4 | 0 | −1 | 0 | −3 | −4 | −2 |
| Sum of quotas | 36 | 108 | 72 | 144 | 144 | 72 | 144 | 144 | 36 |

The weighted sum of quotas is $-252$. Over all $\binom{18}{6}=18564$ subsets of columns, the least sum of the fifteen pair weights is $-4$, as checked in [prepare.py](prepare.py). Sixty such subsets give at least $-240$, a contradiction.

## 2. A rank-eight matrix and its maximal minors

Let $A$ be the full adjacency matrix and $J$ the all-ones matrix. Then $A^2+A=12I+2J$. The spectrum of $A$ is $14^1,3^{54},(-4)^{44}$, from regularity and trace zero. Set

$$
K=27I-9A+J,\qquad M=K/9,\qquad L=3I-A.
$$

The matrix $K$ is positive semidefinite of rank 44 with all nonzero eigenvalues 63. The matrix $L$ has nonzero eigenvalues $-11$ and 44 copies of 7.

**Maximal-minor lemma.** Every principal minor of order 44 of $K$ is a square or seven times a square, including zero.

For a symmetric rational matrix of rank $r$, all nonzero principal minors of order $r$ have the same square class. Indeed the product of the minors indexed by $B,C$ equals the square of the mixed minor on rows $B$ and columns $C$. This follows by factoring the matrix as $X H X^\top$ with $H$ nonsingular of size $r$. Hence the common squarefree part $s$ for $K$ divides the sum of those principal minors, $63^{44}$.

Choose a nonsingular $K_{B,B}$ of size 44. Since $\mathbf1$ is orthogonal to the column space of $K$, there is an index $j$ outside $B$ with

$$
1-\mathbf1_B^\top K_{B,B}^{-1}K_{B,j}\ne0.
$$

Otherwise the columns in $B$ would span $\mathbf1$. On $C=B\cup\{j\}$, subtract the corresponding linear combination of the first 44 rows from the last row and likewise for the columns. The transformed $K_{C,C}$ is the direct sum of $K_{B,B}$ and zero. The rank-one subtraction $9L=K-J$ therefore gives

$$
9^{45}\det L_{C,C}
=-\det K_{B,B}\left(1-\mathbf1_B^\top K_{B,B}^{-1}K_{B,j}\right)^2.
$$

Thus $s$ also divides the absolute sum of the order-45 principal minors of $L$, namely $11\cdot7^{44}$. Only $s=1,7$ are possible. $\square$

Let $N$ denote the near vertex set, $F=973080$, and $C_0=F/3=324360$. The integer matrix $U$ in [prism_search.py](../prism_search.py) satisfies

$$
M_{N,N}^{-1}=U/F,\qquad U\mathbf1=(F/4)\mathbf1,\qquad
\det M_{N,N}=27 F^2.
$$

[prepare.py](prepare.py) checks the matrix product and computes the determinant with integer elimination. The Schur complement after these 36 rows is positive semidefinite of rank at most eight. Multiply its far-by-far block by $F$ and call the result $G$. Since $M_{N,x}=\mathbf1/9-r_x$, we get

$$
G_{xx}=q_x=10C_0-r_x^\top U r_x,\qquad
G_{xy}=C_0-r_x^\top U r_y-F[x\sim y]\quad(x\ne y). \tag{3}
$$

Define $\Delta=243 F^2$. For any equally sized sets of far indices $I,J'$,

$$
\Delta\det (G/F)_{I,J'}=9\det M_{N\cup I,N\cup J'}\in\mathbb Z. \tag{4}
$$

Use near indices first on both sides. Integrality follows from $M=L+J/9$ by multilinearity, since a term using two columns of the rank-one correction vanishes. For a principal minor on eight far indices the right side is the corresponding order-44 minor of $K$ divided by $9^{43}$. By the lemma the integer on the left must be a square or seven times a square.

## 3. Choosing the centre

Retain all six-sets satisfying the two-per-colour rule, the zero-quota exclusions in (1), the nonnegativity in (2), and $q_x\ge0$. In fact every retained $q_x$ is strictly positive. Reduce by the prism motions above that preserve the given colouring up to renaming.

| Case | Before $q$ test | After $q$ test | Motions | Orbits | Centre orbits with $h=0$ | With $h=1$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 69,264 | 28,728 | 36 | 846 | 302 | 447 |
| B | 63,360 | 28,416 | 24 | 1,227 | 477 | 620 |

All the sets in this table are recomputed from the graph rules. [inputs.py](inputs.py) also verifies coverage by a separate loop over all 1,947,792 six-sets per case, checking every orbit assignment.

Since $\sum_xh_x=36$ over sixty far vertices, some $h_x=0$. **Choose a centre $x$ minimizing $q_x$ among the rows with $h_x\le1$ that actually occur in the graph.** Every other occurring row $y$ must satisfy $q_y\ge q_x$ or $h_y\ge2$. Ties are allowed. It suffices to try the $749+1097=1846$ representative centres. Relabelling sends a chosen row to its representative without requiring the completed graph to have any automorphisms.

## 4. Enumerating the eight neighbours

The neighbourhood of $x$ induces a perfect matching, because every edge is in exactly one triangle. Among the six near neighbours of $x$, the $h_x$ edges are already paired. Each of the $d=6-2h_x$ remaining near vertices must be met by a different far neighbour, which then meets no other point of $S_x$. The other $8-d$ far neighbours miss $S_x$ and form one or two matched pairs. The centre and its eight far neighbours will be called a **star**.

These are the necessary conditions used during branching.

1. For any required far edge $yz$, $|S_y\cap S_z|\le1$. At each $p\in S_y$, the value $((I+P)r_z)_p$ is at most one, and conversely. Indeed $y$ is already a common neighbour of $p,z$. Apply this also to every centre edge.
2. Two far neighbours of $x$ already have $x$ as a common neighbour. Their near sets intersect in at most one point, and must be disjoint for a matched pair.
3. The eight sets must sum to $m_x$ from (2). Each coordinate of the remaining demand is 0, 1 or 2.
4. Every principal submatrix of (3) placed so far must be positive semidefinite. On eight rows also use (4).

The search first keeps eligible neighbours by rules 1 and 4 and the centre condition. Pair compatibility tests rule 2 and the three-row condition with the centre. It then tries one row in each of the $d$ groups indexed by the isolated points of $S_x$, choosing a smallest available group first. This changes only the order of the search.

Matched pairs are indexed by their 12-point union. For $d=6$, after the six choices the remaining demand must be exactly one such union. For $d=4$, choose a point still needed once, or any needed point if all demands are two. One of the two matched pairs must cover it. Try every such first pair, requiring its union to cover all points still needed twice. The remaining multiset must be a single 12-point union. These lookups keep all pairs with the required key and check compatibility with the previous choices. In [search.cpp](search.cpp) a preliminary bit table can only bypass a lookup when the key was never inserted. Keys in the full table are compared exactly.

Use the centre and the first seven far neighbours as the eight rows in the maximal-minor test. The eighth neighbour still has to pass the pair and demand checks. The omitted vector is forced in any realization. In the residual Gram representation the sum of the eight neighbour vectors is $-4$ times the centre vector, by $AK=-4K$ and projection away from the near rows. Equivalently this relation follows in the star matrix from (2)–(3). The first exclusion only needs the eight-row principal submatrix.

The arithmetic of both searches is described [below](#arithmetic-and-coverage). The fast search forwards doubtful pivots for exact elimination. The second traversal uses exact elimination already during branching.

## 5. A necessary vertex for each pair of quota two

For each $\{i,j\}\subset S_x$ with $Q_{ij}=2$, one other far vertex $z$ must see both $i,j$. This supplies a short obstruction that rules out the stars.

- $S_z\cap S_x=\{i,j\}$. The two common neighbours $i,j$ force $x,z$ to be nonadjacent and exhaust their common-neighbour quota.
- Consequently $z$ is nonadjacent to all eight far neighbours of $x$ as well. Its entire column in (3) is fixed by its six-set.
- With each neighbour $y$, the intersection $S_z\cap S_y$ has size at most two. If it has size two, that pair must have far quota two. Each two-row Gram matrix must be positive semidefinite.

For each required pair, try all rows in the original table meeting $S_x$ in that pair and passing the two-row test with $x$. We even allow smaller $q$ here. Order the pairs by this list length and then lexicographically. There are at least eight such pairs at every enumerated centre.

First check the eight-row matrix exactly, with a zero pivot allowed only for a zero remaining column. Let its rank be $r$. For each proposed $z$, append its column and diagonal to these eight rows and require positive semidefiniteness. If $r=8$, the last Schur pivot must vanish. If $r=7$, the independent seven rows and $z$ must satisfy the maximal-minor test, including zero. If $r<7$, positivity alone suffices for this test. A single pair with an empty surviving list rules out the whole star. We do not require simultaneous choices for different pairs.

| Case | Forwarded | Fail exact PSD | Rank 6 | Rank 7 | Rank 8 | Pass first pair | Pass first two | Pass first three |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 43,158 | 837 | 0 | 522 | 41,799 | 31 | 0 | 0 |
| B | 102,692 | 1,220 | 32 | 28,835 | 72,605 | 89 | 4 | 0 |
| Total | 145,850 | 2,057 | 32 | 29,357 | 114,404 | 120 | 4 | 0 |

Thus no possible centre survives. This completes the exclusion of A and B and hence of the 18-rung prism. The counts are enumeration records, without a claim that different records represent nonisomorphic stars.

## Arithmetic and coverage

### Exact elimination

[extend.cpp](extend.cpp) starts with the entries of $\Delta G/F$ and the previous pivot $\Delta$. A symmetric elimination step replaces an entry $a_{ij}$ by

$$
\frac{a_{kk}a_{ij}-a_{ik}a_{jk}}{\text{previous pivot}}.
$$

The result is $\Delta$ times a mixed minor of $G/F$, by the determinant identity for bordering a matrix. Thus (4) makes all divisions exact. Skipping a zero pivot with zero column leaves the previous nonzero pivot unchanged. The code checks each quotient by multiplication. It rejects a negative pivot or a zero pivot with nonzero column, and tests a proposed extension using the stored elimination factors.

The shared input reader checks $q\le1{,}400{,}000$ and $|U_{ij}|\le875{,}000$. A raw Gram numerator has magnitude below $33{,}000{,}000$. Initial scaled entries fit in signed 64 bits. The product difference of two pairs of signed 64-bit numbers fits in signed 128 bits. The code uses this wider type before division and checks the converted 64-bit quotient against the full numerator. Failure of a capacity or arithmetic check aborts the run. A valid positive semidefinite matrix would also satisfy Hadamard's bound on its principal minors and Cauchy–Schwarz on its mixed minors.

[audit.cpp](audit.cpp) is a separate traversal using these exact pivots. It eliminates the centre first, so the first projected entry has the form $243(q_xG_{ij}-G_{xi}G_{xj})$. It computes the integer quotient by stripping powers of two from the divisor and inverting its odd part modulo $2^{64}$, then **checks the full integer product**. It reverses the order of equal-size contact groups, stores remaining multiplicities in disjoint masks, and uses a separate open-addressing table for the final pair. It shares the serialized input and the basic reader. The branching routine and arithmetic checks are separate.

### Why the fast filter is one-sided

The faster [search.cpp](search.cpp) uses an integer triangular factor before exact testing. Let $B=2^{24}G$ on a prefix of at most eight rows, and $E=2^{26}$. Start every diagonal at $B_{jj}+E$. If a diagonal remainder is $r$, use $u=\lfloor\sqrt r\rfloor+1$ for that pivot. This rounds its reconstructed diagonal upwards. At an off-diagonal step, let $c$ be the target entry less the partial dot product. Use

$$
v=\left\lfloor c\left\lfloor 2^{48}/u\right\rfloor/2^{48}\right\rfloor .
$$

The signed right shift implements the outer floor in C++20. Square-root guesses are corrected with integer comparisons.

Suppose the true matrix is positive semidefinite. Induct on the entries of each row. All completed row norms squared are at most $2^{24}\cdot1400000+E+10000001$, since $u\le5000000$. The partial new row has squared norm at most its starting diagonal by induction. Cauchy–Schwarz for the partial dot product and for $B$ gives $|c|<2^{46}$. Therefore $|uv-c|<1.25u\le6250000$.

Consider the completed rows up to this pivot and the new row, with just these off-diagonal entries perturbed and with the new diagonal still equal to its starting value. The difference from the original principal block of $B$ has diagonal at least $E$ and at most seven errors per row. Since $7\cdot6250000<E$, this difference is positive definite by strict diagonal dominance. The Schur remainder of the new row is strictly positive. In particular $|v|<5000000$ and the remainder cannot trigger a rejection. This also proves the norm bounds for the next step and closes the induction.

The fast filter can pass a non-PSD matrix. The subsequent unperturbed principal-minor computation returns a zero marker on an early nonpositive pivot. All markers and all positive square-class candidates are checked again. [candidates.py](candidates.py) provides an independent check of the archived second pass with arbitrary-size Python integers. It uses all nine rows, constructs adjugates by bordering nonsingular blocks, and checks each dependence against the other rows. If its basis of size eight omits the centre, its determinant is 16 times the one obtained by omitting a neighbour, by the star relation in §4.

## Cross-check by a second traversal

The exact traversal was completed for all 1,846 centre orbits. Below, “joined” counts compatible final pairs tested at depth seven. The singular count is included in the number produced.

| Case | Centres | Joined | Passed depth seven | Produced | Singular |
| --- | ---: | ---: | ---: | ---: | ---: |
| A | 749 | 796,484,114 | 282,346,767 | 42,321 | 522 |
| B | 1,097 | 1,354,172,642 | 363,042,172 | 101,472 | 28,867 |

After sorting the contacts and the unordered pairs in each record, the 143,793 records agree with the positive semidefinite part of the fast search, including multiplicities and determinants. The two traversals share the input, but compute the branch decisions separately. Reapplying the extension test gave the same survivor counts at every centre, with none left after three slots.

## Reproduction

Use Python 3.10+ and a C++20 compiler supporting signed 128-bit integers, for example GCC on x86-64 Linux. All commands run from this directory. No third-party Python packages are required.

```bash
# Reconstruct the input and separately test all six-sets and orbit assignments.
python3 inputs.py

# Replay the last step from the archived output, including every singular case.
python3 replay.py --mode archive --jobs 4

# Independent check of those same archived candidates, without a C++ compiler.
python3 candidates.py

# Full enumeration with the fast filter, checking every counter and file digest.
python3 replay.py --mode search --jobs 8

# Alternative full enumeration using exact pivots throughout.
python3 replay.py --mode audit --jobs 8
```

For a small run add `--case B --orbit 1040` to a replay command. Omitting both runs all centres. The jobs parameter controls concurrent processes. Each process starts with empty search state. The archive checks alone do **not** establish completeness. Either full enumeration is intended to check that part.

[results.csv](results.csv) lists the case and zero-based orbit, representative row index, $q,h$, padded bit count, admissible matched pairs, branch counts at depths one to six, final lookups and joins, filter count, forwarded count, zero markers, SHA-256, and second-pass counters. Depths five and six in the four-contact case choose the first matched pair. The 12 pass columns count cumulative successful slot tests. The final column is the survivor count.

[audit.csv](audit.csv) records the alternative traversal in the same orbit order. It stores the representative, pair count, branch counters, last four counts in the table above, and the SHA-256 of that traversal's output block. Audit mode checks those values before comparing with the main archive.

[candidates.txt.gz](candidates.txt.gz) concatenates one block per CSV row in order. The block length is the forwarded count in lines. Each line contains nine zero-based row indices (centre, contacts, then consecutive pairs) followed by the scaled determinant or the zero marker. Digests use the uncompressed block with LF endings. The alternative search compares canonicalized stars, allowing a change of order and the removal of invalid fast-pass candidates.

The graph reductions and the enumeration code have not been verified by a proof assistant. The [earlier Lean files](../README.md) cover separate parts of the previous work.
