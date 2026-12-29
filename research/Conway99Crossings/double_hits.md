# Repeated opposite tips and the bound of 105 grids

[中文](double_hits.zh.md) · [Nine degree sequences](double_hits.py) · [All seven-vertex graphs](double_hits.cpp) · [Basic counts](README.md) · [Earlier hand proof of 107](grid_bound.md) · [105 for any number of red lines](grid105.md) · [104 allowing red lines](grid104.md)

**Theorem.** In a putative $\operatorname{srg}(99,14,1,2)$ call triangles lines and induced $3\times3$ rook graphs grids. If no line belongs to six grids, the number of grids satisfies

$$
\boxed{g\le105.}
$$

We use crossings, projections onto parallel lines and a seven-vertex inequality that reduces to nine degree sequences. The [four-line theorem](clique/README.md), the [pointwise bound](density/README.md) and lower bounds on the number of triangle pairs are unnecessary. The repeated-tip count in Section 2 also holds in the presence of red lines. A correction at their intersections gives [109 with red lines allowed](red_bound.md). A check by columns gives [107](grid107.md), and adding a corner lemma gives [106](grid106.md). Both allow red lines. Counting intersections of red lines separately [extends the bound of 105 to at most two red lines](grid106.md).

[Wu and Peng's preprint](https://doi.org/10.5281/zenodo.24834119) and [companion repository v1.1.0](https://github.com/zxcipo753/conway99-symmetry-free-exclusions/tree/v1.1.0) give $g\le108$ and report the exclusion of lines on six grids, called red lines. We have not independently replayed that external computation. A [direct treatment of parallel red lines](grid105.md) gives 105 in full generality.

## 1. A hit specifies a line and a tip

Adjacent vertices have one common neighbour and distinct nonadjacent vertices have two. The fourteen neighbours of a vertex $p$ form seven pairs, each completing a line through $p$. Let $D_p$ be the graph on these lines joining two when they share a grid. Let $d_T$ be the number of grids on $T$. Two intersecting lines determine at most one grid, so the degree of $T$ in $D_p$ is $d_T$ at each $p\in T$. Every vertex outside a grid sees exactly one vertex in it. [Section 1 of the basic count](README.md) also rules out degree five, so all degrees are at most four without red lines.

Let $e_p$ count the edges of $D_p$, equivalently grids on $p$, and $m_p$ count unordered pairs of disjoint edges in $D_p$. Write $n_i(p)$ for the number of vertices of $D_p$ of degree $i$. We have

$$
\sum_p e_p=9g,\qquad m_p=\binom{e_p}{2}-\sum_{T\ni p}\binom{d_T}{2}.
$$

Recall [Section 3 of the crossing count](README.md). Each disjoint edge pair in $D_p$ gives a crossing of two grids at $p$. In each grid the four other vertices nonadjacent to $p$ form a square. The squares are joined by a perfect matching. Select opposite edges that remain opposite edges under this matching. Complete each selected edge and its image to lines. The two lines are disjoint and joined by exactly two edges. On each line the vertex off the joining edges is its tip. Each crossing selects two such pairs and gives one hit on each of the four lines, for a total of $4\sum_p m_p$ hits.

Fix $T$ and a tip $q\in T$. Let $h(T,q)$ be the number of hits on this side over all grids. Let $a_T$ count lines that form such a pair with $T$ with tip $q$ on $T$. This number is independent of $q$ and $a_T\le u_T=12-2d_T$. Indeed the 36 exterior neighbours of $T$ fall into three groups according to which vertex of $T$ they see. Between any two groups the edges form a perfect matching. In each group exactly $a_T$ vertices lie on no triangle across the groups and each grid on $T$ uses two of the remaining vertices.

A pair can be selected at most twice. The centre must be a common neighbour of the tips and, once given, determines both grids. Two centres are nonadjacent, since their edge would otherwise belong to triangles with both tips. In a fixed grid on one side, the two candidate centres are instead the other two points of the transverse line through the tip and are adjacent. Thus two occurrences require a change of grid on both sides. Hence

$$
h(T,q)\le\min(2,d_T)a_T\le\min(2,d_T)u_T.
$$

Let $L$ be the total unused capacity. Individual $\Phi_p$ can be negative.

$$
\begin{aligned}
\Phi_p&=\sum_{T\ni p}\min(2,d_T)u_T-4m_p,\\
L&=\sum_p\Phi_p
=\sum_{q,T\ni q}\bigl(\min(2,d_T)u_T-h(T,q)\bigr)\ge0. \tag{1}
\end{aligned}
$$

## 2. Repetition among pairs selected twice

Let $c_p$ count unordered pairs of **nonadjacent vertices with at least two common neighbours** in $D_p$. We claim

$$
\boxed{L\ \ge\ \sum_p\bigl(4n_2(p)-2c_p\bigr).} \tag{2}
$$

Fix $d_T=2$ and $q\in T$. Let $I,J$ be the two other lines through $q$ sharing a grid with $T$. For a pair $T,U$ selected twice let $r\in U$ be its other tip. One centre belongs to $I\setminus\{q\}$ and the other to $J\setminus\{q\}$. For each choice, the centres have just one common neighbour besides $q$. Thus **there are only four possible positions for $r$**.

For a given $r$ at most two such lines $U$ are possible. Take $a\in T\setminus\{q\}$. Each $U$ supplies a different common neighbour of $a$ and $r$, which are nonadjacent. Let $b(T,q)$ count positions occupied by two such lines. Counting first and second occurrences separately gives

$$
h(T,q)\le a_T+4+b(T,q)\le12+b(T,q).
$$

View a repetition from $r$. Name the lines $U,V$ and write $T=\{q,a,b\}$. The two centres $s,t$ are determined by $q,r$. In $D_r$ the lines $rs,rt$ are two distinct common neighbours of $U,V$, since $T,U$ and $T,V$ were each selected at both centres. Here $rs$ denotes the line containing that edge.

If $U,V$ share a grid, both $a,b$ must lie in it since each sees one non-$r$ endpoint on each of $U,V$. They occupy opposite corners of its far square, because the two joining edges form a matching on each side. Opposite corners are nonadjacent, contradicting the edge $ab$. Thus $\{U,V\}$ is counted by $c_r$.

In general, select one non-$r$ endpoint from each of $U,V$. Their common neighbour other than $r$ is a corner. The four choices give four distinct corners in a $2\times2$ array. The vertices $a,b$ are the ends of a diagonal. Each array has only two diagonals. A diagonal that is an edge uniquely determines its third vertex $q$ and hence $T$. So each $\{U,V\}$ accounts for at most two repetitions. Summing over degree-two lines and their tips gives

$$
\sum_{q,T\ni q,\ d_T=2} b(T,q)\le2\sum_r c_r.
$$

Each corresponding term of (1) is at least $16-12-b(T,q)$, and all others are nonnegative. This proves (2).

## 3. Two nonadjacent degree-four vertices

**Lemma.** Two nonadjacent vertices of degree four in $D_p$ have no common nonneighbour among the other five vertices.

Write $T_i$ for the seven lines at $p$. Pick one non-$p$ endpoint from each of $T_i,T_j$. Their common neighbour other than $p$ is a corner. The four choices give a group $X_{ij}$. Each corner has precisely two common neighbours with $p$, so these 21 groups partition the 84 nonneighbours of $p$.

A vertex $x\in X_{ij}$ has exactly two neighbours among the six corner groups involving $i$. It sees one endpoint of $T_i$ and misses the other. Counting common neighbours with the two endpoints gives $1+2$ in total, of which one is the endpoint already seen and two are corners. If neither label of $x$ is $i$, the same count gives four corner neighbours.

Suppose $i,j$ are nonadjacent vertices of degree four and $k$ is adjacent to neither. Take $x\in X_{ik}$. The four grid partners of $j$ lie outside $i,j,k$. Each corresponding grid $T_j\cup T_l\cup X_{jl}$ supplies one neighbour of $x$ in $X_{jl}$. This exhausts the four neighbours involving $j$, so there are no edges from $X_{ik}$ to $X_{ij}$.

For $y\in X_{ij}$ the unique neighbour in each of the four grids on $T_i$ already lies on $T_i$. Thus its two corner neighbours involving $i$ must both be in $X_{ij}$. These four corners induce a four-cycle. A diagonal edge cannot coexist with a row or column edge. For example, if $x_{00}$ sees $x_{01}$ and $x_{11}$, then $x_{00}$ and the second endpoint of $T_j$ have three common neighbours, namely the first endpoint, $x_{01}$ and $x_{11}$. Hence this cycle consists of all the row and column edges. That gives the excluded grid on $i,j$. $\square$

## 4. The seven-vertex inequality

We now assume that there are no red lines. At any vertex $p$, suppress its subscript. Then

$$
\boxed{22e+\Phi-2n_2+c\le212.} \tag{3}
$$

Equality requires minimum degree at least two and $e=9$ or $10$. At equality with $e=9$ there must be an edge with both ends of degree two.

The formula for $m$ and the degree sum give $\Phi=56+14e-2e^2-8n_0-4n_1-2n_3$. By substitution (3) is equivalent to

$$
c\le K=2(e-9)(e-10)+4+4n_0+n_1+n_3.
$$

Every pair counted by $c$ has at least two paths of length two joining it and both vertices have degree at least two. Removing vertices of degree zero and one deletes at most $n_1$ edges. Thus

$$
c\le\min\left\{\left\lfloor\frac12\sum_i n_i\binom i2\right\rfloor,\quad
\binom{7-n_0-n_1}{2}-e+n_1\right\}.
$$

List the nondecreasing seven-tuples of degrees from zero to four with even sum. If the right side is less than $K$, (3) is already strict. This leaves only the nine rows below. For each fixed degree order process labels 0 to 6 in turn. If the current vertex still needs $s$ edges, choose any $s$ later vertices whose degrees are not yet met. Every edge is decided at its smaller endpoint, so each graph is generated once. Discard graphs violating the lemma in Section 3, then count common neighbours for every nonedge.

| $e$ | Degrees | $K$ | Generated | Kept | Max $c$ | Tight |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 9 | 1222344 | 6 | 82 | 81 | 4 | 0 |
| 9 | 2222244 | 4 | 170 | 170 | 4 | 80 |
| 9 | 2222334 | 6 | 312 | 312 | 6 | 24 |
| 10 | 1223444 | 6 | 63 | 60 | 5 | 0 |
| 10 | 2222444 | 4 | 126 | 126 | 4 | 108 |
| 10 | 2223344 | 6 | 249 | 246 | 6 | 24 |
| 10 | 2233334 | 8 | 460 | 460 | 8 | 12 |
| 11 | 2224444 | 8 | 126 | 108 | 5 | 0 |
| 11 | 2233444 | 10 | 249 | 237 | 7 | 0 |

All 104 tight graphs at $e=9$ contain an edge whose ends have degree two. This proves (3) and its equality conditions.

## 5. Excluding equality at 106

Sum (3) and apply (2) to obtain

$$
22\cdot9g+\frac L2\le
22\cdot9g+L-2\sum_p n_2(p)+\sum_p c_p\le99\cdot212.
$$

The right side is $22\cdot9\cdot106$. At $g=106$ we would have $L=0$ and equality in (3) everywhere. All line degrees would be at least two and each $e_p$ would belong to $\{9,10\}$. Since $9g<99\cdot10$, some vertex would have $e_p=9$. Its point graph has an edge joining two degree-two vertices. This yields a grid $G$ with a row and a column both of degree two.

On a degree-two line $T$, equality term by term in (1) gives 16 hits at each of its three tips over its two grids. Each tip receives at most $a_T\le8$ in each grid. Thus $T$ receives exactly 24 hits in each grid. By the [projection bound (22)](patch.md), for rows $T,U,V$ the number of hits on $T$ in that grid is at most $a_T+a_U+a_V$. Each summand is at most eight, so all are eight and all three rows have degree two. Apply the same argument to the columns. The six lines of $G$ must therefore receive $6\cdot24=144$ hits.

On the other hand at $p\in G$ only $e_p+1-2-2\le7$ grids cross $G$. Each crossing gives two hits in $G$. This allows at most $9\cdot7\cdot2=126$ hits, a contradiction. Hence $g\le105$. $\square$

## 6. Scope of the checks

Each route uses only its standard library to check the local inequality and equality conditions in Section 4 and the final arithmetic. The crossing lemma, the correspondence for repeated tips and the restriction in Section 3 are graph-theoretic arguments.

```sh
python3 -B double_hits.py
g++ -std=c++20 -O3 double_hits.cpp -o double_hits
./double_hits
```

[Python](double_hits.py) generates 1,837 graphs in the prescribed degree orders, keeping 1,800. [C++20](double_hits.cpp) traverses all $2^{21}$ labelled graphs, counts disjoint edge pairs directly and checks (3) in its original form. There are 1,052,793 graphs with maximum degree at most four, of which 1,021,888 survive Section 3. The equality counts at $e=9,10$ are 4,200 and 10,080. Multiplying the tight count in each row above by $7!/\prod_i n_i!$ and summing by $e$ gives the same two numbers.
