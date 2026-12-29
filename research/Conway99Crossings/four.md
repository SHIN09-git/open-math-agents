# The four-line obstruction and a lower bound of 1,284

[中文证明](four.zh.md) · [Four-line theorem](clique/README.md) · [64 local rows](four/bound_shapes.txt) · [Integer certificate](four/) · [Python](four.py) · [C++20](incidence/audit.cpp)

Suppose that an $\operatorname{srg}(99,14,1,2)$ exists. Call a triangle a line and an induced $3\times3$ rook graph a grid. Let $n$ count unordered pairs of disjoint triangles with exactly two edges between them. Write $g$ for the number of grids. Then

$$
\boxed{n\ge1284.}
$$

Consequently there are at least 210,570 induced hexagons and at most 958 induced triangular prisms. Section 3 derives both counts directly from $n$.

## 1. Removing one hundred point graphs

For a point $p$, the graph $D_p$ on the seven lines through it joins two lines when they share a grid. By the [four-line theorem](clique/README.md), $D_p$ contains no clique of size four, independently of the inactive counts on the lines. Among the 587 representatives in the previous point test, 100 contain such a clique. Only 487 need to satisfy the point inequality.

Use the local conditions in the [corner product argument](products.md) and the algorithm of [the deficit enumeration](deficits.md), Sections 1–4, on the [64 multisets in the new table](four/bound_shapes.txt). Each row lists the seven pairs $(d_i,a_i)$ of grid degree and inactive count per fiber. A dash denotes impossibility. A number bounds $\sum_{i\ni p} E_i$ from below. Within each row the enumeration still allows all labeled graphs with the specified degrees, including any containing a four-clique. This gives a valid lower bound on the actual point graphs.

For a numerical entry $b_p$, include $\tau(b_p-\sum_{i\ni p} C_i)$ among the candidates for the extra term $J_p$ in the point inequality. Here $C_i$ is the [basic line charge](excess.md). Take the maximum of the applicable terms. The new 64 rows replace the previous 26 for this certificate.

Keep the original 350 cell types for the grid test. Retaining a type that might arise only in an excluded point graph can only decrease the minimum over a cell's possibilities.

## 2. Eliminating the number of grids

The [integer tables](four/) give

$$
\alpha=100000000,\quad\beta=-805742782,\quad
\eta=12755696,\quad\tau=6207384,\quad Q=\eta+6\tau=50000000.
$$

The contraction coefficient is zero. The [sum over points and grids](balance.md) and [equation (38)](interval.md) give

$$
QD>9\alpha g+99\beta,\qquad D=2(n-2079+9g).
$$

Since $2Q=\alpha$, the terms in $g$ cancel. Thus

$$
100000000(n-1281)>99\beta+100000000(2079-1281)=31464582.
$$

This gives $n>1281.31464582$. The [tip count](README.md) gives $2n=3\sum_i a_i$, now summed over all lines in the graph. Hence $3\mid n$ and $n\ge1284$.

## 3. Counting hexagons from pairs of non-neighbours

Let $P$ and $L$ be the induced triangular prism and hexagon counts. The identity for hexagons also follows from [Reimbayev's induced six-vertex counts, pp. 3 and 6](https://arxiv.org/pdf/2508.03377v2#page=6). Here is a derivation by common-neighbour counts.

Each nonadjacent pair determines an induced square and each square has two diagonals, so there are $99\cdot84/4=2079$ squares. Choose a pair of opposite sides and complete each to its unique triangle. The extra vertices are outside the square, distinct, and have no further neighbours on the square, since each edge has only one common neighbour. If they are nonadjacent the result is a pair counted by $n$. If adjacent they give a prism. The former determines one choice and the latter has three square faces. Thus

$$
n+3P=4158.
$$

Fix an unordered nonadjacent pair $x,y$ with common neighbours $c,d$. Put $U=N(x)\setminus\{c,d\}$ and $V=N(y)\setminus\{c,d\}$. The vertices $c,d$ are nonadjacent since they have both $x,y$ as common neighbours. Call the two vertices in $U$ paired to $c,d$ special. The ten remaining vertices form five mate pairs. Use the same convention in $V$.

In the bipartite graph $B$ of edges between $U$ and $V$, special vertices have degree one and the others degree two on each side. Indeed $u\in U$ has two common neighbours with $y$, one already accounted for in $\{c,d\}$ precisely when $u$ is special. Thus $B$ has 22 edges. Write $s_{xy}$ for the number joining two special vertices and $m_{xy}$ for the number of pairs of disjoint edges whose endpoints on each side are mates.

An induced hexagon with $x,y$ opposite corresponds to two disjoint edges of $B$ with no further edges among their four endpoints. Count these choices as follows.

* There are $\binom{22}{2}-20=211$ pairs of disjoint edges. In $5\cdot2^2=20$ choices the endpoints in $U$ are mates. The same holds for $V$. Add back the $m_{xy}$ choices subtracted twice.
* An extra edge across the two sides would be the middle edge of a three-edge path. It is unique since a square in $B$ would give two vertices on one side at least three common neighbours, counting $x$ or $y$. Such an extra edge is incompatible with a mate pair, which already has its one common neighbour.
* Precisely the edges with both ends ordinary can be middle edges, each in a unique such path. The four special vertices contribute four edge ends, leaving $22-4+s_{xy}=18+s_{xy}$ paths to subtract.

The count is $153+m_{xy}-s_{xy}$. Sum over all 4,158 nonadjacent pairs. Every pair counted by $n$ contributes to $m_{xy}$ just at its two tips. An edge between special vertices must join vertices paired to different common neighbours, since the neighbourhood of each common neighbour is a matching. With $x,c,y,d$ this edge gives a prism. Each prism contributes six times, twice for each of its three square faces. Each hexagon has three pairs of opposite vertices. Thus

$$
3L=4158\cdot153+n-6P,\qquad
L=209286+n\ge210570,\qquad P=(4158-n)/3\le958.
$$

## 4. Reproduction

First verify the structural obstruction as in [Section 5 of the four-line theorem](clique/README.md). The two checks below verify the numerical certificate assuming that theorem. No optimizer is needed. Run in this directory.

```sh
python3 -B four.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --four
```

| Check | Python | C++20 |
| --- | ---: | ---: |
| Local rows | 64 | 64 |
| Labeled complement graphs | 809 | 809 |
| Directed deficit tables | 32,811 | 32,811 |
| After line tests | 13,325 | 13,325 |
| After vector tests | 10,687 | 10,687 |
| Representatives excluded by the four-line theorem | 100 | 100 |
| Point margin lower bound | 279 | 3,837 |
| Grid templates passing cell tests | 3,081 | 3,081 |
| Minimum grid margin | 609 | 609 |

Python considers the original 6,910 label assignments, retaining cell types, then applies the four-line theorem in branches still needing a test. C++ removes representatives with four-cliques before directly checking 316,157,137 remaining assignments. Python gives a conservative point bound and C++ reports the actual minimum in its enumeration. Both check the finite inequalities with integers. The mathematical reductions are given here and in the linked proofs.
