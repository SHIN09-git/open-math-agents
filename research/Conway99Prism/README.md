# A seven-column restriction for Conway’s 99-graph and certificates for coloring B

Research note by @SHIN09-git with Codex, 28 November 2026.

Fix a triangle in a hypothetical Conway 99-graph. Suppose the 36 vertices adjacent to the triangle, outside the triangle itself, induce two 18-cycles joined at corresponding positions. Call this graph the prism, and call the two vertices at position $j$ column $j$, numbered modulo 18. Each of the remaining 60 vertices is adjacent to **at least one prism vertex in every seven consecutive columns**. This holds for every coloring consistent with the chosen triangle. The existence of a 99-graph remains open. [Left to Solve problem](https://lefttosolve.com/p/Conway99Graph.conway99Graph)

## Previous work and the two remaining colorings

The three colors identify the three vertices of the triangle. In desk note **#77539**, **@willspag** excluded the prism with both rings colored `012` periodically in phase. The same note also excluded the distinct template consisting of a 36-cycle with an antipodal matching. We use the triangle decomposition from this work and the commuting-matrix argument of @willspag’s **#58167** to recover regular degree 14 from the original pair conditions. Notes **#80009** and **#83265** give further obstructions under cyclic symmetry of a two-color pairing. Our seven-column result puts no symmetry condition on the completed graph or the pairing. [Note #77539](https://lefttosolve.com/api/desk/board?problem=Conway99Graph.conway99Graph&since=77538) · [Note #58167](https://lefttosolve.com/api/desk/board?problem=Conway99Graph.conway99Graph&since=58166) · [Notes #80009 and #83265](https://lefttosolve.com/api/desk/board?problem=Conway99Graph.conway99Graph&since=80008)

There are two remaining prism colorings up to rotation, reflection, interchange of the rings and renaming the colors. Read each six-symbol block three times along its ring. A row is the set of six prism neighbors of **one** far vertex. Each row has two vertices of each color. A completion requires 60 compatible rows and eight far neighbors for each far vertex.

| Coloring | Upper / lower ring | Rows passing local common-neighbor counts | Also meeting every seven columns | Passing the matrix bound |
| --- | --- | ---: | ---: | ---: |
| A | `001122` / `122001` | 69,264 | 55,062 | 28,728 |
| B | `001221` / `221001` | 63,360 | 51,984 | 28,416 |

These are counts of labeled six-sets for a single row. The enumeration tests the $3^4$ starting color assignments, generates the rings, checks closure and reduces by the indicated symmetries. [Independent integer enumeration](prism_search.py)

## Why seven columns suffice

For the adjacency matrix $A$ of the 99-graph, $A^2=12I-A+2J$, with $J$ the all-ones matrix. Thus $K=27I-9A+J$ satisfies $K^2=63K$ and is positive semidefinite. Let $H$ be its 36-by-36 prism block. The proof gives an explicit integer matrix $U$ satisfying $HU=8{,}757{,}720I$. Applying positivity to the prism together with one far vertex bounds the energy of its six neighbors $S$ by

$$
E(S)=\sum_{i,j\in S}U_{ij}\le 3{,}243{,}600.
$$

If $S$ misses seven consecutive columns, all six neighbors are in the other eleven. Among the $\binom{22}{6}=74{,}613$ possible sets there, the minimum energy is **3,329,890**. With upper-ring labels 0–17 and lower-ring labels 18–35, the set $\{0,3,10,18,24,28\}$ attains it when the strip starts at column 0. Rotation covers all 18 starting columns. Lean proves the matrix bound, the finite minimum and the conclusion from the original graph predicates. The main declaration is `ConwayPrism.original_far_hits_every_seven`. [Matrix identity](PrismSpectral.lean) · [Energy bound](PrismArc.lean) · [Finite minimum](PrismCover.lean) · [All far vertices and rotations](PrismTriangle.lean) · [Theorem for the original predicates](ConwayBridge.lean#L89)

## What the coloring B certificates exclude

**Twenty-four single rows.** The row $S=\{0,8,9,11,21,31\}$ passes the single-row matrix bound. An integer weighting of the prism pairs gives a total score of $-2$ for all 60 rows, while $S$ scores $+2$. If $S$ is present, each of the 4,283 potentially negative companion rows is excluded by a principal-matrix test. The other 59 rows therefore cannot supply the required $-4$. Prism symmetries give 24 distinct labeled rows, all among the 28,416 above. This leaves **at most 28,392** candidates for any B completion. [Integer weights and tests](PrismBWeight.lean) · [Graph argument](PrismBWeightGraph.lean) · [The 24 images](PrismBImages.lean)

**A symmetric class of pairings.** Keep only colors 0 and 2 in each row. If the resulting collection of four-sets is invariant both under rotation by six columns and under reflection $j\mapsto 1-j$, exactly 12 labeled pairings meet the two-color quotas. In every one of them, even prism vertex 2 of the remaining color has no allowed choice. The symmetry assumption here concerns the projected pairing alone. A separate explicit pairing outside this class forces vertices 2 and 23 to share four far neighbors where their quota is one. [Symmetric enumeration](PrismBMatching.lean) · [Separate pairing](b-forced-projection.json) · [Forced overlap](PrismBForced.lean)

**The fixed 44 rows.** Each prism pair has a quota for how many far neighbors it must share. After subtracting the 44 listed rows, only 219 of 630 pairs still have capacity. Join pairs with residual capacity. The resulting graph contains 11 cliques of size five and **zero** of size six, so there is no possible 45th row. A short witness is the pair $(19,33)$. Its quota is two, it has been used once, and the two endpoints have no common neighbor in the residual graph. Lean derives the obstruction for any assignment of these 44 rows to distinct far vertices. [44-row certificate](b-six-packing.json) · [Kernel proof](PrismBFixed44.lean)

**Maximum overlap with the original 44.** Give each row the sum of its 15 pair weights. Among all $66^3=287{,}496$ six-sets with two vertices per color, every listed row scores at least 500 and every other row scores at least zero. The required pair counts fix the total score of a completion at 14,419. Retaining 29 listed rows would require at least 14,500. Thus any full B completion retains **at most 28** of these 44. [Integer weights](b-fixed44-weights.json) · [Lean bound](PrismBFixedOverlap.lean) · [Independent enumeration](b_fixed_extension.py)

**A different 45-row packing.** Exchanging five of the original rows for six others gives a partial packing of 45. It passes the checked pair constraints, including those forced by mandatory far edges. Its residual pair graph again has no six-clique, so this particular packing admits no 46th row. Whether either coloring admits all 60 rows and the required far edges remains open. [45-row certificate](b-six-packing-45.json) · [Exchange and residual check](b_fixed_extension.py)

Two auxiliary layouts distribute 330 and 334 of the required 360 prism-to-far incidences over 60 rows. Both fix a color-0/2 pairing from the excluded symmetric class. Any attempt to complete them would first have to change that pairing. [330 incidences](b-partial-layout.json) · [334 incidences](b-partial-334.json)

## Replay the checks

The seven-column theorem and the fixed-44 obstruction use only `propext`, `Classical.choice` and `Quot.sound`. Some B enumerations use Lean’s native evaluator (`native_decide`), including those for the 24 excluded rows, the symmetric pairing class and the bound of 28. The Python verifiers recalculate these certificates with integer arithmetic. The 45-row exchange and its residual graph are checked by Python. [Axiom reports and certificate output](verification.txt)

From this directory, run the independent checks with standard-library Python 3.10 or later, with assertions enabled.

```sh
python prism_search.py
python b_neighborhoods.py --packing b-six-packing.json --partial b-partial-layout.json --partial b-partial-334.json --forced-projection b-forced-projection.json
python b_fixed_extension.py
```

For Lean, use version **4.33.1** and **formal-conjectures** at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. In that checkout, with its dependencies available, run the commands below, replacing the path with the absolute location of this directory. The replay compiles the proof modules, runs `leanchecker` on each and prints the theorem axiom reports. Omitting `--with-b` replays the five modules for the seven-column theorem alone. [Pinned upstream file](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Conway99Graph.lean) · [Replay script](replay.py)

```sh
lake build FormalConjectures.Wikipedia.Conway99Graph
lake env python /path/to/Conway99Prism/replay.py --with-b
```
