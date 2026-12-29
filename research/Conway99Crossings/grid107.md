# At most 107 grids with red lines allowed

[中文](grid107.zh.md) · [Stronger bound of 106](grid106.md) · [15 rows of weights](grid107.txt) · [Python](grid107.py) · [C++20](grid107.cpp) · [Index](README.md)

**Theorem.** In a putative $\operatorname{srg}(99,14,1,2)$, call triangles lines and induced $3\times3$ rook graphs grids. Call a line on six grids red. The number $g$ of grids satisfies

$$
\boxed{g\le107.}
$$

This allows red lines and uses neither the four-line theorem nor the single-point bound. Without red lines the [stronger bound of 105](double_hits.md) holds. [Wu and Peng](https://doi.org/10.5281/zenodo.24834119) and their [companion code](https://github.com/zxcipo753/conway99-symmetry-free-exclusions/tree/v1.1.0) report 108 and the exclusion of red lines. Their six-prism computation has not been rerun here.

Compared with the [previous bound of 109 allowing red lines](red_bound.md), we keep track of the specific tips at which hits occur. Three integers per column suffice to bound the hits on the three rows at that column. Grids with at least two red lines in each direction admit a shorter argument.

## 1. Crossings and unused hits

We use [Sections 1 and 3 of the basic count](README.md) and [Sections 1–3 of the repeated-tip argument](double_hits.md). We recall the facts needed, including where red lines enter.

The vertices of $D_p$ are the seven lines through $p$. Two are adjacent if they share a grid. Each edge determines a unique grid. A line $T$ has the same degree at its three points, namely the number $d_T$ of grids on it. Write

$$
d_T\in\{0,1,2,3,4,6\},\qquad u_T=12-2d_T.
$$

Degree five is impossible. Two nonadjacent vertices of degree four have no common nonneighbour among the remaining five vertices. These are the only two restrictions used in the seven-vertex check.

Let $e_p,m_p$ count edges and unordered pairs of disjoint edges. Let $n_2(p),r_p$ count vertices of degrees two and six, and $c_p$ count nonedges with at least two common neighbours. With $R$ red lines, $\sum_p e_p=9g$ and $\sum_p r_p=3R$.

A pair of disjoint edges of $D_p$ corresponds to two grids meeting only at $p$, called a crossing. The two squares of points not adjacent to $p$ in the respective grids are joined by a perfect matching. Choose two opposite edges that map to opposite edges. Completing each chosen edge and its image to lines gives two pairs of disjoint lines with exactly two joining edges per pair. Choose once at each crossing and count one hit on each of the four lines. The point missed by the joining edges on either line is its tip.

Fix $T$ and a tip $q$. There are $a_T\le u_T$ possible partner lines. A given pair can be chosen at most twice and both grids must change for the second occurrence. Thus there are at most $u_T$ hits with tip $q$ in a given grid and at most $\min(2,d_T)u_T$ over all grids. In particular **a red line cannot be hit**.

Let $h_G(T)$ count all hits on $T$ in $G$ over the three tips. Put

$$
\begin{aligned}
\Phi_p&=\sum_{T\ni p}\min(2,d_T)u_T-4m_p,\qquad L=\sum_p\Phi_p,\\
L_G&=\sum_{\substack{T\subset G\\d_T\le2}}(3u_T-h_G(T)).
\end{aligned}
$$

For a line of degree one or two, summing $3u_T$ over its grids gives exactly the total allowance at its three tips. All other lines contribute nonnegative amounts to $L$. Together with [equation (2) of the repeated-tip count](double_hits.md), this gives

$$
0\le\sum_G L_G\le L,\qquad
\sum_p\bigl(\Phi_p-4n_2(p)+2c_p\bigr)\ge0. \tag{1}
$$

For the second inequality, group second hits at a fixed tip of a degree-two line by the position of the opposite tip. There are only four positions. If two partner lines occur at the same position, they form a pair counted by $c_p$ there. Each such pair accounts for at most two repetitions. This argument allows red lines.

## 2. Two red rows and two red columns

**Lemma.** If $G$ has at least two red rows and at least two red columns, every red line in the graph is in $G$. In particular $R\le6$.

A crossing with $G$ would hit two rows or two columns. This would hit a red line, so no grid crosses $G$.

Suppose a red line $T$ meets $G$ at $p$ without being contained in it. Choose another line through $p$ distinct from $T$ and the two grid lines. As $d_T=6$, this line spans a grid with $T$, meeting $G$ only at $p$, a contradiction.

If $T$ is disjoint from $G$, take $x\in T$ and its unique neighbour $p$ in $G$. The line containing $xp$ spans a grid $H$ with $T$. The grids share $p$ and cannot cross, so they share a line $U$. As $T$ misses $G$, it is parallel to $U$ in $H$.

By the [colouring lemma](colour.md), if two lines in a parallel triple have $a=0$, so does the third, and a line belongs to at most one such triple. Both triples of $G$ satisfy this condition, so $a_U=0$. Now $a_U=a_T=0$ in $H$, giving a second such triple through $U$, a contradiction. $\square$

The seven-vertex check below gives

$$
22e_p+\Phi_p-2n_2(p)+c_p\le212+15r_p. \tag{2}
$$

By (1), the left side sums to at least $198g+L/2$. Hence $198g\le99\cdot212+45R$ for every $R$. If the lemma applies,

$$
198g\le20988+270=21258<21384=198\cdot108.
$$

This settles the special case. We now assume no grid of this kind occurs.

## 3. Cell weights

For $p\in G$, let $i,j$ be the degrees of its row and column. The number of grids crossing $G$ at $p$ is

$$
k=e_p+1-i-j\in\{0,\ldots,10\}.
$$

It counts edges of $D_p$ disjoint from a specified edge, hence at most the ten edges on the remaining five vertices. Give this cell weight $w(i,j,k)$. Each line of the [table](grid107.txt) starts with $\min(i,j),\max(i,j)$ followed by eleven entries in order $k=0,\ldots,10$.

Let $W_p$ be the sum over edges of $D_p$ and $W_G$ the sum over the nine cells of $G$. Both count the same point-grid incidences, so $\sum_p W_p=\sum_G W_G$. Count red lines in each triple of parallel lines in $G$. Let $C_G$ count the red lines in triples containing at least two red lines. The colouring lemma gives $\sum_G C_G\le R$.

Using the same weights we check

$$
100e_p+\Phi_p+3\bigl(\Phi_p-4n_2(p)+2c_p\bigr)+10r_p-W_p\le981, \tag{3}
$$

$$
W_G\le L_G+30C_G. \tag{4}
$$

To see why this suffices, (1) and (4) imply $\sum_p W_p\le L+30R$. The left side of (3) therefore sums to at least $100\sum_p e_p$. Hence

$$
100\cdot9g\le99\cdot981,\qquad
100g\le10791<10800.
$$

It remains to check the local inequalities.

## 4. Three counts per column

Write the row degrees as $\alpha_1,\alpha_2,\alpha_3$ and the column degrees as $\beta_1,\beta_2,\beta_3$. In cell $(i,j)$ let $x_{ij}$ crossings hit the other two rows and $y_{ij}$ hit the other two columns. The choices at one cell need not all agree, so we allow every split with

$$
x_{ij}+y_{ij}=k_{ij}\le10.
$$

If either of the other rows is red then $x_{ij}=0$. If either of the other columns is red then $y_{ij}=0$. Let $\ell_i$ count the other rows of degree at most two and $t_j$ the other columns of degree at most two. Moving the hits in (4) to the left gives

$$
\sum_{i,j}\bigl(w(\alpha_i,\beta_j,k_{ij})+\ell_i x_{ij}+t_j y_{ij}\bigr)
\le30C_G+3\sum_{\substack{T\subset G\\d_T\le2}}u_T. \tag{5}
$$

Fix column $j$. For each allowed $x=0,\ldots,10$, maximize over $0\le y\le10-x$ respecting the red-line restrictions,

$$
F_{ij}(x)=\max_y\bigl(w(\alpha_i,\beta_j,x+y)+\ell_i x+t_j y\bigr).
$$

Only three values of $x$ remain to be chosen. For $\{h,i,l\}=\{1,2,3\}$, the crossings in cells $(i,j)$ and $(l,j)$ that choose the row direction all hit row $h$ with the same tip in column $j$. Consequently

$$
x_{ij}+x_{lj}\le12-2\alpha_h. \tag{6}
$$

Maximize $\sum_i F_{ij}(x_{ij})$ over the triples satisfying these three constraints. Add the three column maxima. This relaxes the restrictions between columns, so the result still bounds the left side of (5) from above. Interchange rows and columns and take the smaller of the two bounds.

For example, with row degrees $(2,2,2)$ and column degrees $(4,4,6)$, all crossings in the first two columns must hit rows. The column maxima are $9,9,51$, summing to 69. Transposing gives 126. The smaller bound 69 is below the right side of 72 in (5).

## 5. Reproduction and coverage

Optimization helped find the integer weights. Verification uses the standard libraries and the [weight table](grid107.txt). Run from this directory.

```sh
python3 -B grid107.py
g++ -std=c++20 -O3 grid107.cpp -o grid107
./grid107
```

[Python](grid107.py) fixes nondecreasing degrees, [chooses forward neighbours](double_hits.py) and uses $m_p=\binom{e_p}2-\sum_{T\ni p}\binom{d_T}2$. The two restrictions leave 11,657 graphs. Restoring the degree orders gives the same counts as [C++20](grid107.cpp) over all $2^{21}$ labeled graphs. The latter counts disjoint edges for each edge separately. Twice their sum is $4m_p$.

| $r_p$ | 0 | 1 | 2 | 3 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Maximum left side of (2) | 212 | 225 | 242 | 192 | 42 |
| Right side of (2) | 212 | 227 | 242 | 257 | 317 |

No other $r_p$ occurs among retained graphs. Of the 1,106,813 labeled graphs, 7,875 attain equality in (3).

Each parallel triple has 35 multisets of degrees. Up to transposition there are $\binom{36}2=630$ pairs of multisets, of which 15 are handled by Section 2. Python tests the remaining 615 by enumerating triples per column. The bound of Section 4 is tight for 16. C++20 checks all $5^6=15,625$ ordered assignments. Section 2 covers 169. On each of the remaining 15,456 assignments the first two counts give an upper limit for the third, so a prefix maximum suffices. The 102 tight assignments agree with the Python count after restoring labels. Local equality does not establish that a configuration occurs in a Conway graph.
