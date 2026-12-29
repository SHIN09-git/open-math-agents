# Counting both joining edges gives a lower bound of 1,314

[中文](bridges.zh.md) · [Index](README.md) · [92 local cases](bridges/bound_shapes.txt) · [Coefficients](bridges/) · [Python](bridges.py) · [C++20](incidence/audit.cpp)

**Theorem.** In an $\operatorname{srg}(99,14,1,2)$, the number $n$ of unordered pairs of disjoint triangles joined by exactly two edges satisfies

$$
\boxed{n\ge1314.}
$$

Call a triangle a line and an induced $3\times3$ rook graph a grid. The degree $d_T$ of a line counts the grids on it. A line of degree six is red. The [red-line count](red_cube.md) gives $n\ge1350$ in the presence of a red line. Assume from now on that there is none.

Pairs with one side of degree zero cannot be selected at a crossing of grids. Pairs with a side of degree one can be selected at most once. Counting along their two joining edges lets us estimate the loss from the seven lines through a point.

## 1. A cycle count at a joining edge

Fix an edge $py$ and let $I$ be the unique line on it. The twelve neighbours off $I$ of each point of $I$ form a fibre, consisting of six mate pairs. Edges between any two fibres form a perfect matching by the [basic count](README.md).

Contract each mate pair in the fibre at $p$ to a vertex and label it by the line $T$ it forms with $p$. Do the same at $y$, using labels $U$. The matching gives a 2-regular bipartite multigraph. Delete the components consisting of two parallel edges. The remaining components are even cycles of length at least four. Their vertices correspond precisely to split pairs, those with images in different mate pairs under this matching.

**Each remaining edge gives one pair counted by $n$ with joining edge $py$.** The fibres are disjoint. The only common neighbour of $p,y$ lies on $I$, so all other edges between $T$ and $U$ must come from the matching. There are exactly two joining edges if and only if the mate pairs have just one matching edge between them. Conversely, any pair counted by $n$ occurs in this way at either of its two joining edges. Summing over graph edges counts it exactly twice.

Choose any class of lines $\mathcal A$. Suppose exactly one split vertex on one side of the bipartite graph has its label in $\mathcal A$. Its cycle has another vertex on that same side. Thus the cycle contains both classes and at least two edges change class. These two edges suffice even when the singleton condition holds on both sides.

Let $S_{\mathcal A}(p)$ count neighbours $y$ for which the singleton condition holds on the $p$ side. Let $N_{\mathcal A}$ count unordered pairs in $n$ with just one line in $\mathcal A$. We have proved

$$
\sum_p S_{\mathcal A}(p)\le2N_{\mathcal A}. \tag{1}
$$

## 2. Reading a lower bound from one point

The fibres of a line $T$ all have the same number $a_T$ of inactive points, those off the triangles that meet all three fibres. Fix $p\in T$. As $y$ runs over its fourteen neighbours, $T$ occurs as a split pair exactly $a_T$ times.

Indeed, fix another line $I$ through $p$ and take $y$ to be either of its other points. If $I,T$ share a grid, both matchings preserve the pair. Otherwise the number of splits is $t_{TI}$ in the [directed deficit notation](cuts.md), the number of inactive points in the mate pair of $I$ as viewed from $T$. Summing over $I$ gives $a_T$.

Keep the lines in $\mathcal A$ through $p$ with $a_T>0$. Write $s$ for the sum of their $a_T$ and $m$ for the largest, or zero for the empty set. Start with

$$
L_{\mathcal A}(p)=\max(0,2m-s).
$$

If exactly two lines remain and they share no grid, also take the maximum with $2+(s\bmod 2)$. Then $S_{\mathcal A}(p)\ge L_{\mathcal A}(p)$.

* Among the $m$ splits of a line attaining the maximum, at most $s-m$ can occur together with another member of the class.
* If only $T,U$ remain and they share no grid, a split of one based on the other must be a singleton. There are $t_{TU}+t_{UT}\ge2$ such splits. Since each neighbour contributes zero, one or two splits from this class, the number of singletons has the parity of $s$.

For instance, two such lines with counts two and three guarantee three singletons. The difference of the counts alone gives one.

## 3. Sharing the spare capacity

Use $\mathcal A_0=\{T:d_T=0\}$ and $\mathcal A_1=\{T:d_T\le1\}$ and abbreviate $L_i=L_{\mathcal A_i}$. Write $H$ for the class of lines of degree at least two. Let $N_{01},N_{0H},N_{1H}$ count pairs in $n$ of the indicated degrees or classes. By (1),

$$
\sum_p (L_0(p)+L_1(p))\le 2N_{01}+4N_{0H}+2N_{1H}. \tag{2}
$$

A pair of type $0,H$ crosses both cuts and must pay twice.

Use [the crossing bound (4)](README.md) and [the line allocation (14)](excess.md). For each pair counted by $n$, a positive-degree side $T$ has capacity $2B+\min(2,d_T)U_{s(T)}$ with [label](excess.md) $s(T)$. In the absence of red lines each selection of the pair costs $B(1+[d_T=1])+U_{s(T)}$ on that side. A pair can be selected at most twice and must use different grids for the two selections. The tip and axis inequalities are unchanged.

| Degrees | Maximum selections | Guaranteed spare capacity | Cost in (2) |
| --- | ---: | ---: | ---: |
| $0,1$ | 0 | $2B+U_1$ | $2c$ |
| $0,H$ | 0 | $2B+2U_{s(H)}$ | $4c$ |
| $1,H$ | 1 | $B+U_{s(H)}$ | $2c$ |

A line with $a_T=0$ occurs in no pair counted by $n$. Thus only label 1 is needed at degree one and only $2,3,4,7$ in $H$. Take $c=500000$, $B=520025$. The minimum of the four high-label prices $U$ is 497256. Hence $c\le B$ and $2c\le B+U_{s(H)}$, as required for all three rows. Pairs within one class need only the original bounds.

All four [triple bonuses](bridges/bound_coefficients.txt) are zero here. Thus the same spare capacity is never assigned to a small-line triple. The local bounds on excess still enter through a maximum. The term from (2) is added separately after taking that maximum.

## 4. Summation and verification

Use the [marked-line correction $H_p$](cuts.md) and add

$$
235051H_p+500000\big(L_0(p)+L_1(p)\big)
$$

to the left of the [point inequality](balance.md). The first term sums to a nonpositive quantity and §3 pays for the second. Apply the line and vector checks of the [1,308 bound](cuts.md) to [92 local cases](bridges/bound_shapes.txt). None requires either special table from §3 of that proof. The [summation formula](interval.md), with $g$ the number of grids, gives

$$
2Q(n-2079+9g)>9\alpha g+99\beta,\qquad
Q=\eta+6\tau=2073442+6\cdot1321093=10000000.
$$

For $\alpha=20000000$, $\beta=-155150000$, the grid terms cancel and

$$
20000000(n-1311)>150000.
$$

Since $3\mid n$, we have $n\ge1314$. The [six-vertex identities](four.md) give at least $209286+1314=210600$ induced hexagons and at most $(4158-1314)/3=948$ induced triangular prisms. Existence remains open.

The [four-line theorem](clique/README.md) and the [local grid bound of eleven](density/README.md) are separate inputs with their own reproduction instructions. Run the integer checks in this directory with

```sh
python3 -B bridges.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --bridges
```

| Check | Python | C++20 |
| --- | ---: | ---: |
| Labelled complements | 1,094 | 1,094 |
| Deficit tables / after line tests / after initial vector tests | 13,479 / 2,518 / 1,932 | 13,479 / 2,518 / 1,932 |
| Removed by clique, cancellation and split tests, in order | 26 / 89 / 888 | 26 / 89 / 888 |
| Removed by norm 14 / raised by last pair | 160 / 185 | 160 / 185 |
| Point margin | at least 15 | minimum 46,016 |
| Admissible grid templates / all | 3,081 / 3,570 | 3,081 / 3,570 |
| Minimum grid margin | 142 | 142 |

Python uses branch and bound and reports lower bounds on unexpanded branches. C++ checks 313,090,713 assignments across the 421 retained point graphs. Both compute point margins independently in integer arithmetic.
