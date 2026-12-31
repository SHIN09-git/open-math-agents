# Counting pairs of triangles in a putative Conway graph

**Result.** In an $\operatorname{srg}(99,14,1,2)$ let $n$ count unordered pairs of disjoint triangles with exactly two edges between them, and $g$ count induced $3\times3$ rook graphs. Then

$$
n\ge1338,\qquad g\le96.
$$

The first inequality implies at least **210,624 induced hexagons** and at most **940 induced triangular prisms**. The existence question remains open. No symmetry or prescribed subgraph is assumed.

[中文说明](README.zh.md) · [Bound of 1,338 in Chinese (PDF)](output/pdf/conway-joint1338-zh.pdf) · [Source and page guide](paper/joint/) · [Bound of 96 in Chinese (PDF)](output/pdf/conway-grid96-zh.pdf) · [Source and page guide](paper/linebudget/) · [Previous bound of 99 in Chinese (PDF)](output/pdf/conway-grid99-zh.pdf) · [Source and page guide](paper/nine/) · [Earlier proof of 1,326 in Chinese (PDF)](output/pdf/conway-triads-zh.pdf) · [Source and page guide](paper/triads/) · [Earlier proof of 1,305 in Chinese (PDF)](output/pdf/conway-odd-zh.pdf) · [Source and page guide](paper/odd/) · [Previous bound of 104 in Chinese (PDF)](output/pdf/conway-grid104-zh.pdf) · [Source](paper/diagonals/) · [Previous proof of 105 in Chinese (PDF)](output/pdf/conway-grid105-zh.pdf) · [Source](paper/total/) · [Vertex bound in Chinese (PDF)](output/pdf/conway-grid-bounds-zh.pdf) · [Source](paper/grids/) · [Four-line theorem in Chinese (PDF)](output/pdf/conway-four-lines-zh.pdf) · [Source](paper/four/) · [Proof of 1,284](four.md) · [Four-line theorem and checks](clique/README.md) · [64 local cases](four/bound_shapes.txt) · [Python numerical check](four.py) · [C++20 numerical check](incidence/audit.cpp) · [Integer tables](four/)

**[Matching the fibre data to the corners gives 1,338.](joint.md)** Each base prescribes the groups of two neighbours of each corner. From 74 matrices we get 115,028 complete tables. Only 513 pass the individual equations and a matching argument on two grid groups excludes them all. Two neighbour tests corroborate the last step. Summing gives $1024(n-1335)\ge51$. Use $3\mid n$ to conclude. [Code and tables](joint/)

**[At most 96 grids.](density/linebudget.md)** Seven forbidden subgraphs and a charge computed on each line bound the local scores. At nine-grid points, two methods select the same [142 high scores](density/linebudget/high.txt) from 122,359 matrices. Seven admit complete corner tables. All 24,858 tables fail the adjacency equations. With at least 97 grids the nonnegative total would be at most −12,285. [Reproduction](density/linebudget.md#6-reproduction)

**[Earlier bound of 97.](density/gap.md)** With 98 grids, exactly nine points would lie in eight grids each and form a grid themselves. A score with nonnegative total gives at most 621 on these nine points and at most −630 on the other ninety. The [two checks](density/gap.md) agree on the counts and maxima for [122,359 matrices](density/gap/scores.txt).

**[Square matchings and the bound 98.](density/squares.md)** A vertex on nine grids and no red line lies on exactly one line in no grid. The [square matching search](density/squares/) excludes all 76 local graphs covering all seven labels. The [last partial graph](density/squares/last.txt) takes two trials at one corner to [check separately](density/squares/last.py). With 99 grids, counting along bridges forces at least 495 repetitions, while composing three matchings along a line allows at most 396.

**[Previous bound of 99.](density/nine.md)** Every vertex on no red line lies in at most nine grids. The check covers 3,146,772 tables across [75 complements](density/nine/all75.txt). Two successive block tests suffice for each of the [last four tables](density/nine/four58.txt). Replay them separately with [Python](density/nine/four.py) or [C++20](density/nine/finish.cpp). A [second proof](density/nine/endpoints.md) uses two endpoint differences and a [standalone checker](density/nine/endpoints.py). A red line gives the [stronger bound of 86](red_cube.md).

**[Unselected pairs from three lines give 1,326.](triads.md)** A triple of small lines can force unused pairs. Reserve a unit for each charged side, compare cells within each grid and check five additional deficit tables. The point inequalities give $316(n-1323)\ge9$, and $3\mid n$. [Python](triads.py) and [C++20](incidence/capacity.cpp) with the `--triads` option agree on the [838 scores](triads/bound_shapes.txt). A [short check](triads/local.py) tests the cycle, line-pair and grid inequalities separately.

**[Repeated tips and split pairs give 1,323.](repeats.md)** A repetition needs a diagonal edge and at least two common neighbors in the point graph. Splitting the cost by the type of the high line on each cycle avoids double counting. This gives $310(n-1320)\ge66$, then use $3\mid n$. Run [Python](capacity.py) or [C++20](incidence/capacity.cpp) with `--repeats` for the [419 scores](repeats/bound_shapes.txt). The [cycle check](repeats/cycles.py) is optional.

**[Three fibers give 1,320.](fibers.md)** If exactly one pair of two inactive vertices in one fiber has both links, some fiber contains such a pair with just one link. Combining this with singletons of either degree class gives $196(n-1317)\ge60$. Use $3\mid n$. Run [Python](capacity.py) or [C++20](incidence/capacity.cpp) with `--fibers` to check [332 scores](fibers/bound_shapes.txt) and 454 point graphs.

**[Selection capacity gives 1,317.](capacity.md)** The smaller of the two grid degrees limits how often crossings can select a line pair. Counting the loss across two thresholds gives a single point inequality. Summing yields $78(n-1314)\ge72$, then use $3\mid n$. This uses the [four-line theorem](clique/README.md) and needs no prior local grid bound. Start with [Python](capacity.py) or [C++20](incidence/capacity.cpp) to check the [210 scores](capacity/bound_shapes.txt) and all 454 point graphs.

**[Counting both joining edges gives 1,314.](bridges.md)** Contract the mate pairs on either side of a joining edge and remove the double-edge components. Counting changes of degree class around the remaining even cycles bounds the loss at grid crossings. Checking [92 local cases](bridges/bound_shapes.txt) and the [integer coefficients](bridges/) gives $20000000(n-1311)>150000$. Use $3\mid n$. The [Python](bridges.py) and [C++20](incidence/audit.cpp) checks independently enumerate 13,479 deficit tables.

**[A cut identity on seven labels gives 1,308.](cuts.md)** Split the seven lines through a point into two sets. Their internal corner vectors have equal sums, restricting edge counts between corner groups. Bounding the number of marks hit per unit of excess and checking [162 local cases](cuts/bound_shapes.txt) gives $20000000(n-1305)>3600$. Use $3\mid n$. The [Python](cuts.py) and [C++20](incidence/cuts.hpp) checks independently enumerate 24,602 deficit tables and use the same [integer coefficients](cuts/).

**[Four mate pairs give the bound of 1,305.](mates.md)** A line on two grids leaves four mate pairs per fibre. If there are no edges between two corresponding corner groups, any matching splitting both pairs must split all four. Together with vector cancellation on five labels, the [107 local cases](mates/bound_shapes.txt) give $n>1302.048$. Now use $3\mid n$. The [Python](mates.py) and [C++20](incidence/mates.hpp) tests agree on the counts starting from 11,595 deficit tables.

**[Odd line excess gives the bound of 1,302.](odd.md)** A line on no grid with three inactive vertices per fibre has odd excess. Its three vertices cannot all have zero local excess. Together with three matching rules and a forced alternating square, the [63 local cases](odd/bound_shapes.txt) give $n>1299.177$ in the absence of red lines. [Python](odd.py) and [C++20](incidence/audit.cpp) check the integer inequalities. Now use $3\mid n$ and the bound of 1,350 with a red line below.

**[Directed deficits give the bound of 1,296.](oriented.md)** Two assignments to the seven lines through a vertex cannot occur. Orienting the nongrid pairs leaves three cases. [Python](oriented.py) checks three integer inequalities with corner sums bounded below by 20, 8 and 4, respectively, although each sum has to vanish. [C++20](incidence/oriented.hpp) independently excludes 21 labelled symmetric matrices. In the absence of red lines, check [38 local cases](oriented/bound_shapes.txt) and the [global count](incidence/audit.cpp). The hand proof below handles red lines. The [six-vertex counts](four.md) give the two conversions.

**[A red line forces at most 86 grids and at least 1,350 triangle pairs.](red_cube.md)** A red line belongs to six grids. The remaining 60 vertices outside the line and its neighbourhood split into 20 lines. Join lines on certain grids. Six binary coordinates and a neighbour parity argument show that each component has at most one cycle. This part is by hand. Together with the earlier [red-free result](redfree.md), this also gives an unconditional bound of 1,290 with a shorter table of [17 local cases](redfree/bound_shapes.txt).

**[An earlier bound of 95 for intersecting red lines.](red_points.md)** Two such lines meeting at a vertex determine a grid. Each of its four cells off both lines belongs to at most seven grids. Counting in both directions gives $3g\le287$. Also, when $g\ge91$, every point $p$ on a red line satisfies $g+e_p\le108$, where $e_p$ counts the grids through it. Both proofs are by hand.

**[At least 36 lines are in at most two grids and ten prisms.](split.md)** These lines cover every vertex, with at least nine excess incidences. Counting both preserved and split mate pairs along each line gives $130(3|\mathcal L|-99)\ge792$ for the set $\mathcal L$ of such lines. If transverse lines intersect, at least 37 are needed. [Python](split.py) and [C++20](split.cpp) check 39,831 triples and 4,032,284 labelled point graph and mark combinations. All 803 output rows agree byte for byte.

**[At least 34 lines are in at most two grids and ten prisms.](spread.md)** The pointwise cover below gives 33. At equality each vertex would have just one such line. Weighting the preservation of mate pairs along each line gives a vertex sum exceeding the line bound by at least 198. The exclusion of equality can be checked by hand. [Python](spread.py) and [C++20](spread.cpp) also verify 82,416 matching cases and 197 vertex assignments.

**[A transverse line has at most two transverse partners.](partners.md)** A line is transverse if it is a face of twelve triangular prisms. The two triangular faces of a prism are partners. Two disjoint transverse lines with no edges between them have exactly three common partners, all non-transverse. Any line has at most four transverse partners. The argument uses a sum of squares and a count of outer triangles, without enumeration.

**[Every vertex lies on a triangle in at most two grids and ten prisms.](density/cover.md)** At least 33 such lines are needed. Equality would partition the 99 vertices into triangles. The argument allows red lines and excludes 23 point graphs for an uncovered vertex. [Python](density/cover.py) and [C++20](density/cover.cpp) agree on all 2,962,080 tables.

**[Earlier bound of 103 grids.](grid103.md)** At two fixed tips, draw each line pair selected twice as a bipartite edge. A correction for reversing the tips cancels globally. With no red lines this gives $511\cdot9g\le4831\cdot99$, violated by 27 at $g=104$. [Python](grid103.py) and [C++20](grid103.cpp) use [29 certificates](grid103.txt) for the seven-vertex inequality. All 321 rows of the distributions on 1,021,888 labelled graphs agree byte for byte. The row count below handles red lines.

**[At most eleven grids contain any given vertex.](density/README.md)** This second consequence of the four-line theorem is independent of the triangle-pair bound. At least twelve grids would leave 44 possible graphs on the seven lines. Two implementations agree on all 30,670 tables of corner values. Adjacency tests leave just one table, in which two nonadjacent vertices can share at most one neighbour instead of the required two. If [exactly eleven grids contain a vertex](density/eleven.md), a line through it must lie on six grids. This additional check covers 140,388 tables.

**[On a line in no grid, each vertex lies on at most nine grids.](density/ten.md)** For ten grids through a vertex on no red line, this earlier check excluded 30 of the 75 possible point graphs, including all five with an isolated vertex. Two implementations compare 2,113,840 tables. The [full check](density/nine.md) excludes the other 45 as well.

**[Earlier row bound of 102 for a red line.](red_rows.md)** A red line is a triangle on six grids. If at least two lines of a ruling are red, then $g\le90$. With exactly two, $g\le87$, hence $n\ge1296$. This proof uses signs of prism matchings and permutations of five objects.

**[Short proof of 104 without weights.](slots.md)** Count distinct ordered pairs of tips of open arrows, then count extra uses at the other end. With the red-line bound above this needs just one integer inequality on seven-vertex graphs of maximum degree at most four. [Python](slots.py) and [C++20](slots.cpp) agree on all 115 rows of the distribution.

**[Another proof of 104, treating red lines directly.](grid104.md)** Let $R$ count red lines and $P,C$ the counts of pairs of red lines parallel in a grid and intersecting, respectively. A repetition involves two blocks of corners. A corner serving as a tip cannot also be a diagonal endpoint for another repetition in the same block. Together with the [colouring lemma](colour.md) and [15 rows of weights](grid104.txt), this gives

$$
(2385+189R)(105-g)\ge54+756(R-P)+118C,\qquad P\le R.
$$

[Python](grid104.py) and [C++20](grid104.cpp) each check 1,106,813 labeled point graphs and 15,625 ordered grid assignments. All 743 rows of distributions agree byte for byte. The proof uses neither the large corner enumerations nor the external exclusion of red lines. The [earlier proof of 105](grid105.md) uses a [prism lemma](parallel.md) about the other grids meeting a parallel triple of red lines.

The [earlier bound of 106](grid106.md) includes two other results. For degrees $2222446$ the [corner lemma](density/opposite.md) lowers the repetition limit from twelve to ten. Both implementations enumerate 2,374,040 tables. The 2,859 passing the single-corner check agree byte for byte, and none pass the block test. A separate count of points on exactly two red lines gives 105 directly for at most two red lines. The earlier bounds of [107](grid107.md) and [109](red_bound.md) also allow red lines.

**With no red lines there are [at least 1,290 triangle pairs](redfree.md).** In this case a [shorter proof of the grid bound of 105](double_hits.md) reduces to nine degree sequences and is independent of the four-line theorem. With no red lines a separate [hand proof gives 107](grid_bound.md). [Wu and Peng](https://doi.org/10.5281/zenodo.24834119) report the exclusion of such lines. Their six-prism computation has not been independently rerun here. The [twenty-line argument](red_cube.md) deals independently with the case when they occur.

**Four lines through a point cannot pairwise span grids.** Here a line is a triangle. The four lines would force the twelve corners on the other three lines to induce a union of cycles. Two implementations start with 483,041 labeled configurations and agree on all 2,696 covers. Square matchings and common-neighbour tests leave 192 induced graphs on 51 vertices. Each violates the least-eigenvalue bound. They fall into four isomorphism classes of 48 graphs each. Page 5 of the four-line supplement lists [four integer witnesses](clique/witnesses.txt), each giving a quadratic form of $-2$.

The [earlier paper (PDF)](output/pdf/conway-crossings.pdf) and [source and page guide](paper/) cover the proof of 1,272 and its equality case. A [contraction argument](interval.md) restricted equality to exactly 92 grids. [Separation on a four-grid line](separation.md) raised the bound to 1,275. For the [bound of 1,278](products.md), [two inner products](moments.md) would each have to equal $-14$ in the respective oriented configurations, but summing their entries gives at least $-12$. This rules out both configurations. [Enumerating 495 deficit tables](deficits.md) on 49 labeled graphs for 26 more local cases gives 1,281. The four-line theorem eliminates 100 point graphs and the new integer tables give 1,284.

Read §1–3 below, the local reductions in [the excess argument](excess.md) and the [ruling argument](ruling.md) including its [colouring lemma](colour.md), then [the patch and projection bounds](patch.md), [the nineteen-point configuration](triple.md), [alternating patch vectors](cycle.md) with the [four-bit obstruction](alternation.md), [the twelve-corner restriction](resolution.md), [mate matchings](neighbors.md) and [the weighted sum](balance.md). Continue with [the contraction term](interval.md) and [separation](separation.md), then [the product argument](moments.md) and [the resulting inequalities](products.md). Continue to [the deficit tables](deficits.md) and [the final sum](four.md). For 1,284, first run the [structural check](clique/README.md) in Section 5, then run `python -B four.py` here or [compile and run `audit --four`](four.md). Both stages have a C++20-only route. The programs check finite enumerations and integer inequalities. The graph reductions are mathematical arguments.

The earlier certificates can be run separately. Run `python -B deficits.py` for 1,281, `python -B cycle.py` for 1,272, `python -B interval.py` for the equality restriction, `python -B separation.py` for 1,275 and `python -B products.py` for 1,278. Use `python -B verify.py` for §4–5 and the high-grid bound, `python -B zero.py` for [zero excess](zero.md), `python -B excess.py` for [the bound $n>g+1146$](excess.md), `python -B incidence.py` for [the bound 1,245](incidence.md), `python -B ruling.py` for [the bound 1,251](ruling.md), and `python -B patch.py` for [the bound 1,257](patch.md).

## Context

We use the grid and crossing method of [Cinna Davis](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/grid_intersections.md) and the subsequent notes by [@orda-aska](https://itsdavis.com/solved-conjectures/docs/conway-99-crossings/#review-status-attribution-and-prior-resolution-search) [on the first crossing count](https://itsdavis.com/solved-conjectures/docs/conway-99-crossings/proof/), [red lines](https://itsdavis.com/solved-conjectures/docs/conway-99-crossings/refinement/) and [the lower bound 1,224](https://itsdavis.com/solved-conjectures/docs/conway-99-crossings/crossings/). These sources give the main definitions and several of the reductions in Sections 1–3. We give details so the finite verification can be read on its own.

Two changes matter here. A three-common-neighbor obstruction removes the exceptional loss for a pair of low-degree lines. Also, at each of the three tips of a line in a grid, the number of usable crossings has its own upper bound. We combine these bounds with weights that depend on the degree of the transverse line. Linear programming helped find the weights. Only integer inequalities enter the proof.

## 1. Lines, grids and deficits

Write **line** for a triangle. The neighbors of a point $p$ induce seven independent edges, since every edge has exactly one common neighbor. Thus there are seven lines at $p$. A **grid** consists of nine points, adjacent just when they have the same row or the same column. Each of its six rows and columns is a line.

An exterior point has exactly one neighbor in a grid. Two would exceed the common-neighbor quota for those grid points. There are $9(14-4)=90$ edges leaving the grid and 90 exterior points. Also, two nonadjacent grid points determine the grid. They determine a square by their two common neighbors. The third points on its sides give the four other points on the same two rows and columns. The remaining point is the unique common neighbor of the two third points on opposite sides. Hence distinct grids sharing an edge intersect in exactly its line. With no shared edge they meet in at most a point.

Let $D_p$ have the seven lines through $p$ as vertices, with two joined if they lie in a grid. A pair lies in at most one grid, by the nonadjacent-pair property. Write $e_p$ for the edge count and $m_p$ for the number of unordered disjoint edge pairs. The degree $d_T$ of $T$ in $D_p$ counts all grids on $T$, independently of $p\in T$. Call a line **red** when $d_T=6$. We have

$$
\sum_p e_p=9g,\qquad
m_p=\binom{e_p}{2}-\sum_{T\ni p}\binom{d_T}{2},\qquad M=\sum_p m_p.
$$

Fix a line $T$. For each of its points take the twelve neighbors off $T$ as a fiber. The three fibers are disjoint, with six mate pairs in each. Between any two fibers there is a perfect matching. Indeed, a vertex of the first fiber and the base point of the second have one common neighbor on $T$ and one in the second fiber.

A grid on $T$ uses one mate pair in each fiber, with the matchings on them forming two triangles across the fibers. Different grids use disjoint pairs. Five grids would leave a single mate pair in each fiber. If the remaining matchings close up they give a sixth grid. Otherwise the remaining six vertices form $K_{3,3}$, impossible by the common-neighbor bound. Hence

$$
d_T\in\{0,1,2,3,4,6\}.
$$

A vertex in a fiber is **active** if it belongs to a triangle across the three fibers. The matchings preserve activity. Write $a_T$ for the number of inactive vertices per fiber. It is at most $12-2d_T$. In particular a red line has $a_T=0$.

For a pair counted by $n$, the two joining edges are disjoint by uniqueness of the triangle on an edge. On either line, the vertex missed by these edges is its **tip**. For a fixed line $T$ and tip $u\in T$ there are exactly $a_T$ such pairs. Match the two fibers based at the other two points of $T$. Each matched edge determines the other line. Its third point is adjacent to $u$ precisely for the active matches, and cannot see either of the other two base points. This proves

$$
2n=\sum_T 3a_T=\sum_p\sum_{T\ni p}a_T,\qquad 3\mid n.
$$

For distinct $T,U$ through $p$, let $\delta_T(T,U)$ be the number of inactive vertices in the mate pair $U\setminus\{p\}$ relative to $T$. It lies in $\{0,1,2\}$, and the sum over the six choices of $U$ equals $a_T$. In the opposite direction, $2-\delta_U(T,U)$ counts the matchings from this fiber that send the pair to another mate pair. To see both rules, label $T=\{p,a_0,a_1\}$ and $U=\{p,b_0,b_1\}$. For each $i,j$ let $x_{ij}$ be the common neighbor of $a_i,b_j$ other than $p$. These four points are distinct because each has just two neighbors in the neighborhood of $p$. An edge $x_{0j}x_{1j}$ witnesses activity of $b_j$ relative to $T$, and $x_{i0}x_{i1}$ witnesses activity of $a_i$ relative to $U$.

Both deficits vanish for a grid pair. On a nonedge of $D_p$ we have

$$
\delta_T+\delta_U\ge 2. \tag{1}
$$

Here are details of the missing-edge obstruction from the [first crossing argument](https://itsdavis.com/solved-conjectures/docs/conway-99-crossings/proof/). Four of the indicated edges give a grid. Three give a grid missing an edge. In either case a diagonal among the $x_{ij}$ would create a second triangle on an indicated edge. In the three-edge case let $h$ be the indicator of these nine points, $A$ the adjacency matrix, $J$ the all-ones matrix, and $W=3I-A+J/9$. The identity $A^2+A=12I+2J$ gives $AW=-4W$, $W^2=7W$ and $W\mathbf1=0$. The integral vector $z=Wh$ satisfies

$$
\|z\|^2=7(3\cdot9-2\cdot17+9)=14,\qquad \sum_i z_i=0.
$$

Each sign has total mass at most seven. The eigenvalue equation forces every entry to have absolute value at most one. There are seven of each sign, and every negative position has at least four positive neighbors. Counting positive pairs at negative positions gives at least $7\binom42=42$, the full capacity $2\binom72$. The endpoints of the missing edge are positive and already have a zero-valued common neighbor inside the patch, a contradiction.

Summation now gives a nonnegative **excess**

$$
D=\sum_p\sum_{\{T,U\}\notin E(D_p)}(\delta_T+\delta_U-2)
  =2(n-2079+9g)\ge0. \tag{2}
$$

Nonedge sums always run over distinct unordered vertices.

## 2. A local obstruction for small inactive sets

**Lemma.** For every nonedge $\{T,U\}$ of $D_p$ we have $a_T+a_U\ge4$.

In fact, if $\delta_T=2$ and $\delta_U\le 1$, then $a_T\ge4$. The splitting rules in §1 give two inactive mates $x,x'$ in the first fiber for $T$ whose matched images $y,y'$ in the second are also mates. In the third fiber, the two images of $\{x,x'\}$ and the two images of $\{y,y'\}$ must be disjoint. An intersection from aligned indices would make an active triangle. For a crossed intersection, say $z$ adjacent to $x'$ and $y$, the nonadjacent pair $x',y$ already has the three common neighbors $x,y',z$. Thus the third fiber contains at least four inactive points.

A fiber cannot have just one inactive point, since the three inactive singletons would form a triangle. Therefore a sum below four on a nonedge would force one of the two $a$'s to vanish. By (1) this forces deficits $(2,0)$ up to order and the preceding argument rules it out. $\square$

At a point $p$ let $z$ count lines of degree zero, $y$ count lines of degree at most one, and $h$ count edges between two degree-one vertices of $D_p$. Put

$$
P_p=z(z-1)+2[z=2],\qquad
B_p=y(y-1)-2h+2[y=2,\ h=0],
$$

using brackets for a truth value in $\{0,1\}$. We have the pointwise bounds

$$
\sum_{T\ni p,\ d_T=0} a_T\ge P_p,\qquad
\sum_{T\ni p,\ d_T\le1} a_T\ge B_p. \tag{3}
$$

Indeed the sum over either set includes at least two from each internal nonedge by (1). If there are exactly two lines and they are nonadjacent in $D_p$, use the lemma. This proves (3) separately at each point.

## 3. Crossing counts by tip

An unordered disjoint edge pair in $D_p$ gives two grids $G,H$ meeting only at $p$. Call this a **crossing** with center $p$. In each grid the four points nonadjacent to $p$, excluding $p$ itself, form a square. Each such point has one neighbor in the other grid, also in its square. A neighbor adjacent to $p$ would be a third common neighbor with $p$. Hence there is a bijection between the squares. At least two edges go to edges, since there are only two diagonals. If one edge goes to an edge, so does its opposite.

Choose one such pair of opposite edges per crossing, together with its images. The two matched edge pairs give two different pairs counted by $n$. In each, the lines through the matched edges have tips adjacent to $p$ on different lines through $p$, so the tips are nonadjacent. The two lines are disjoint and the joining edges form a matching. Call each of the four line occurrences in these two pairs a **hit**. Each hit specifies its line, its tip and its grid. There are $4M$ hits. A red line cannot be hit.

For any pair counted by $n$, a witnessing center is a common neighbor of its tips. Given this center, each grid is determined by the center and a nonadjacent endpoint of the corresponding matched edge. Thus the pair is chosen at most twice. Two different centers would be nonadjacent, since their edge could not lie in triangles with both tips. In a fixed grid containing a particular side of the pair, the two candidate centers are adjacent, being the other two points on the line transverse at the tip. Hence the grids for the two occurrences must be distinct on **each** side.

Fix a line $L$ of a grid $G$ and a point $q\in L$. The number of hits in $G$ with that line and tip is at most $a_L$. This is the **tip bound**. Summing over all grids, a line $L$ has at most $3\min(2,d_L)a_L$ hits.

Write $r_p$ for the number of red lines through the center. For a hit of a degree-one line in $G$, assign a bonus $t$ as follows.

| Condition | $t$ |
| --- | ---: |
| $r_p\ne 1$ | 1 |
| $r_p=1$ and the red line through $p$ belongs to $G$ | 2 |
| $r_p=1$ and that line lies outside $G$ | 0 |

Write $H_1$ for the sum of these bonuses. Then

$$
4M+H_1\le 2\sum_p\sum_{T\ni p,\ d_T>0}a_T. \tag{4}
$$

To check (4), give a pair counted by $n$ two units for each side of positive degree. A pair used at a crossing has two such sides. Two occurrences use four hits, and neither side can have degree one. For just one occurrence, the two hits have total bonus at most two, since at most one of the two grids can contain the unique red line at the center.

## 4. The first certificate for a high grid count

All coefficients below are integers. Define

$$
Q=49500,\quad b=16669,\quad c_0=40456,\quad c_1=6740,\quad
\alpha=407000,\quad \beta=-3500000.
$$

Use $u_3=6929,\ u_4=7118$ with other $u_i=0$. The transverse weights $F(i,j)$ are zero except for the following entries.

| $i\backslash j$ | 1 | 2 | 3 | 4 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 7118 | 7118 | 7118 | 7118 | 1924 |
| 2 | 6929 | 905 | 6929 | 7118 | 7759 |

### The grid inequality

At a cell $p$ of a grid $G$, let $i,j$ be the degrees of the row and column. The number of crossings at $p$ involving $G$ is

$$
k=e_p+1-i-j,
$$

the number of edges of $D_p$ disjoint from this grid's edge. The weight $w(G,p)$ is indexed by $(\min(i,j),\max(i,j),k,\min(r_p,2))$. Each line of [cells.txt](cells.txt) gives these four integers and the weight, which may be negative.

Sort the three row degrees and the three column degrees, transposing so the row triple is lexicographically first. This gives a template. Equal degrees on a given side are interchangeable. In [tips.txt](tips.txt), the first two fields are the triples, followed by terms `sid=value` with three single digits $s,i,d$. They assign $\lambda_{G,L,q}\ge0$ when $L$ is a row ($s=0$) or a column ($s=1$) of degree $i$ and the transverse line at $q$ has degree $d$. An omitted term or template means zero. Put

$$
\mu_{G,L}=\max\left(0,\sum_{q\in L}
  \bigl(\lambda_{G,L,q}-F(d_L,d_{L^\perp(q)})\bigr)\right),
$$

where $L^\perp(q)$ denotes the transverse line in $G$. For a hit on $L$ at tip $q$ use the cost

$$
u_{d_L}+[d_L=1]\,b\,t+\lambda_{G,L,q}.
$$

The first finite inequality is

$$
\sum_{p\in G} w(G,p)+\sum_{L\subset G}(12-2d_L)\mu_{G,L}
\ \le\ \sum_{\text{hits in }G}\mathrm{cost}. \tag{5}
$$

**How to verify (5).** The chosen opposite edges of the square in $G$ hit either the two rows not through $p$, each with tip in the column through $p$, or the two columns not through $p$, each with tip in the row through $p$. A direction hitting any red line is unavailable. At a fixed cell and type, take the smaller admissible cost for the two hits and multiply it by $k$. This allows all crossings there to use the cheaper direction. When $k=0$ simply take zero. Subtract the cell weight. Minimize separately at each cell over all types from the seven-vertex graphs with the given incident degrees. These independent minima are valid even when they cannot occur simultaneously. The sum over the nine cells has to cover the $\mu$ term. This is exactly the test in `grid_slack`.

Sum (5) over all grids. At one line $L$ in one grid, the tip bound gives

$$
\sum_{\text{hits on }L\text{ in }G}\lambda_{G,L,q}-
   (12-2d_L)\mu_{G,L}
\ \le\ a_L\sum_{q\in L} F(d_L,d_{L^\perp(q)}).
$$

Indeed the first sum is at most $a_L\sum_q\lambda_{G,L,q}$ and $a_L\le 12-2d_L$. For the other two cost terms use the total hit bound and (4). Add $4bM$ on the left and combine with (3). This yields

$$
\sum_p\left(4b m_p+\sum_{G\ni p}w(G,p)+c_0P_p+c_1B_p\right)
\ \le\ \sum_p\sum_{T\ni p}\theta_p(T)a_T, \tag{6}
$$

where, for $d=d_T$,

$$
\theta_p(T)=2b[d>0]+\min(2,d)u_d+
   c_0[d=0]+c_1[d\le1]+\sum_{U\sim_{D_p}T}F(d,d_U).
$$

The transverse sum counts each incident grid once at this point. A red line has zero inactive count, so its coefficient is immaterial.

### The point inequality

For a nonedge $T,U$ write $x=\theta_p(T),y=\theta_p(U)$. From (1) and $0\le\delta_T,\delta_U\le2$,

$$
x\delta_T+y\delta_U
\le Q(\delta_T+\delta_U-2)+2\max(x,y,x+y-Q). \tag{7}
$$

Checking $(2,0),(0,2),(2,2)$ suffices by linearity. The second finite inequality is

$$
4b m_p+\sum_{G\ni p} w(G,p)+c_0P_p+c_1B_p
 -2\sum_{\{T,U\}\notin E(D_p)}\max(x,y,x+y-Q)
 \ >\ \alpha e_p+\beta. \tag{8}
$$

**How to verify (8).** Label a seven-vertex graph in nondecreasing degree order. At vertex $i$, edges to earlier vertices have been chosen. Try every subset of later vertices, discarding only a final degree of five or a decrease in degree. Every graph required here has such a labeling. No graph atlas or isomorphism library is used. The same enumeration supplies all possible cell types in (5).

The verifier checks 12,418 ordered graphs and 194 cell types. There are 35 unordered triples from five positive degrees with repetitions, giving 630 templates up to transposition. The smallest right-minus-left margin in (5) is **6**. The smallest left-minus-right margin in (8) is **14**.

## 5. Summation and consequences

The right side of (6) is a sum over nonedges of $x\delta_T+y\delta_U$. Apply (7), then (8). Since $\sum_p e_p=9g$,

$$
QD>9g\alpha+99\beta=Q(74g-7000),\qquad n>28g-1421. \tag{9}
$$

If $g\le94$, (2) gives $n\ge2079-9g\ge1233$. If $g\ge95$, (9) gives $n>1239$, hence $n\ge1242$ by divisibility. Thus equality at 1,233 would require $g=94$ and zero excess at every nonedge.

The [zero-excess argument](zero.md) proves that $D=0$ forces $g\le93$. This excludes 1,233, so $3\mid n$ gives **$n\ge1236$**. The second certificate uses parity of the number of mixed mate pairs and separates two types of degree-two line.

## 6. Refinements and six-vertex counts

The [line-by-line excess argument](excess.md) gives $n>g+1146$. This uses a case in which three small lines force pairs that cannot be used at a crossing. If $g\ge94$ this gives $n>1240$, hence $n\ge1242$ by divisibility. If $g\le93$, (2) already gives $n\ge1242$. Equality at 1,242 requires $93\le g\le95$.

The [red-line identity](incidence.md) uses the fact that the grids on a red line partition its external neighbors. It rules out $n\le1242$ in two cases, $g=93$ and $g\ge94$. Smaller grid counts already give $n\ge1251$ by (2). Thus **$n\ge1245$**.

The [colouring lemma](colour.md) shows that a red line can be parallel to another red line in at most one grid. The [ruling certificate](ruling.md) uses this to prove $n>1061+2g$. A second set of weights uses the fact that any positive excess at a point occurs on a nonedge of $D_p$. It yields $5(n-1248)>6(g-93)$, hence **$n\ge1251$** by (2) and divisibility.

The [nine-point patch and projection argument](patch.md) shows that some nonedges permit only even deficits. It also bounds the number of crossings centred on each row or column in a given direction. Together these give $8n>9206+9g$, hence **$n\ge1257$**. Equality requires $92\le g\le94$.

The [nineteen-point configuration](triple.md) forces the [twelve corners to obey a partition constraint](resolution.md) if the four remaining lines share at least five grids. The resulting enumeration rules this out. The [alternating vectors](cycle.md) and the [four-bit argument](alternation.md) force extra line excess for three multisets and exclude two families of assignments. Using further [mate matching restrictions](neighbors.md), the [combined inequality](balance.md) is $D>18g-1620$. Substituting (2) cancels $g$, giving $n>1269$ and hence $n\ge1272$. With the [additional inequalities](separation.md), the lower bound becomes $n>1272.0209535$, giving $n\ge1275$. The [corner product bound](products.md) strengthens this to $n>1275.64264674$, hence $n\ge1278$. [Enumerating local deficits](deficits.md) gives $n>1278.23422518$ and hence $n\ge1281$. The [four-line obstruction and updated point test](four.md) give $n>1281.31464582$, hence **$n\ge1284$**.

There are $99\cdot84/4=2079$ squares because each nonadjacent pair determines one square and each square has two diagonals. Completing opposite sides to lines counts each pair in $n$ once and each triangular prism three times. The prism count is $(4158-n)/3\le958$. Finally, in [R. Reimbayev, *The Subgraphs of Order Six of the Family of Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$*, pp. 3, 6](https://arxiv.org/pdf/2508.03377v2#page=6), the counts $n_3,n_{12}$ are our $n$ and the induced hexagon count. Substituting 99 and 14 in the formula for $n_{12}$ gives $209286+n\ge210570$. A [direct double count](four.md) gives the same identity.

The certificates are finite computations with written reductions. They have not been checked by a proof assistant or independently peer reviewed.
