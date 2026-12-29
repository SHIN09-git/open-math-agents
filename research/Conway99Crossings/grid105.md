# At most 105 grids in a putative Conway graph, allowing any number of red lines

[中文](grid105.zh.md) · [Three parallel red lines](parallel.md) · [15 rows of integer weights](grid105.txt) · [Python](grid105.py) · [C++20](grid105.cpp) · [Index](README.md) · [104 allowing red lines](grid104.md)

**Theorem.** In an $\operatorname{srg}(99,14,1,2)$ the total number $g$ of induced $3\times3$ rook graphs satisfies

$$
\boxed{g\le105.}
$$

Call these rook graphs grids, triangles lines, and lines on six grids red. This bound permits any number of red lines. The proof uses a colouring, vectors on triangular prisms, crossings and two local integer checks. It is independent of the four-line theorem, the pointwise grid bound and the large corner enumerations. The existence question remains open.

Earlier arguments give 105 [without red lines](double_hits.md) and [with at most two](grid106.md). [Wu and Peng](https://doi.org/10.5281/zenodo.24834119) and their [companion code](https://github.com/zxcipo753/conway99-symmetry-free-exclusions/tree/v1.1.0) report 108 and the exclusion of red lines. We neither rely on that external computation nor rerun it. We handle red lines directly. When a parallel triple has exactly two red lines, the third cannot be hit. When all three are red, a [restriction on degrees of prism faces](parallel.md) controls the fifteen other parallel triples containing these lines.

## 1. Point graphs and crossings

We use [Sections 1 and 3 of the basic count](README.md) and [Sections 1–3 of the repeated-tip argument](double_hits.md). We recall the definitions and sums.

Adjacent vertices have one common neighbour and distinct nonadjacent vertices have two. The graph $D_p$ joins two of the seven lines through $p$ when they share a grid. Intersecting lines determine at most one grid. Thus each edge gives a grid, and the number $d_T$ of grids on a line $T$ equals its degree at each of its three points. Each exterior point has exactly one neighbour in a given grid. Write

$$
d_T\in\{0,1,2,3,4,6\},\qquad u_T=12-2d_T.
$$

Here [degree five is impossible](README.md). Also [nonadjacent vertices of degree four have no common nonneighbour among the other five vertices](double_hits.md). These are the only two restrictions on the point graphs used in the check.

Let $e_p$ count edges, $m_p$ unordered pairs of disjoint edges, $n_2(p),r_p$ vertices of degree two and six respectively, and $c_p$ nonedges with at least two common neighbours. With $R$ red lines, $\sum_p e_p=9g$ and $\sum_p r_p=3R$.

A pair of disjoint edges of $D_p$ gives two grids meeting only at $p$, a crossing. The two squares of points nonadjacent to $p$ in the grids are joined by a perfect matching. Fix one pair of opposite edges mapping to opposite edges and complete the two edges and their images to lines. Call these lines hit. Each crossing receives just one choice, hitting the two rows or the two columns missing $p$ on each side. Two corresponding lines on opposite sides have exactly two joining edges. The point missed by these edges on either side is the tip. If the two rows are hit, both tips lie in the column through $p$.

For fixed $q\in T$, the number of possible partner lines at tip $q$ is $a_T$, independent of $q$, with $a_T\le u_T$. A line pair can be selected at most twice, and both grids must change for the second occurrence. Thus a given tip has at most $u_T$ hits in one grid and at most $\min(2,d_T)u_T$ in all its grids. In particular **a red line cannot be hit**.

## 2. Unused hits by line degree

Let $h_G(T)$ count hits on $T$ in $G$ over its three tips. Group unused hits by degree, writing

$$
\begin{aligned}
L_d&=\sum_{T:\, d_T=d}\left(3\min(2,d)u_T-\sum_{G\supset T} h_G(T)\right)\ge0,\\
\Phi_p&=\sum_{T\ni p}\min(2,d_T)u_T-4m_p,\qquad
\sum_p\Phi_p=L_1+L_2+L_3+L_4 .
\end{aligned} \tag{1}
$$

The equality counts four hits per crossing and uses $L_0=L_6=0$. Individual $\Phi_p$ can be negative.

**Degree two.** [Section 2 of the repeated-tip count](double_hits.md) gives

$$
L_2\ge4\sum_p n_2(p)-2\sum_p c_p. \tag{2}
$$

Here is the reason. Fix a tip $q$ on a degree-two line $T$. For a pair selected twice, the two centres lie one on each of the two lines through $q$ sharing a grid with $T$, with two choices on each. Their common neighbour other than $q$ is the opposite tip $p$. Each of its four possible positions permits at most two partner lines selected twice. If $b(T,q)$ positions have two each, there are at most $8+4+b(T,q)$ hits, leaving at least $4-b(T,q)$ unused. At each such position the two partners give a pair counted in $c_p$, and the other two points on $T$ form a diagonal of its four corners. Each pair has at most two diagonals, so $\sum b(T,q)\le2\sum c_p$.

**Two red lines in a triple.** The rows and columns of a grid each form a parallel triple. By the [colouring lemma](colour.md), two lines with $a=0$ in a triple force the third to have $a=0$, and a line belongs to at most one such triple. For a triple $S$ with exactly two red lines and a third of degree $d$ equal to 3 or 4, put

$$
V(S)=12(12-2d).
$$

Otherwise put $V(S)=0$. Write $V_G$ for the sum over the two triples. The third line above is never hit. Its contribution to $2L_d$ is $2\cdot3\cdot2(12-2d)$ and is used only once. Hence $\sum_G V_G\le2L_3+2L_4$.

Set $z_1=2,z_2=1,z_3=z_4=z_6=0$ and write

$$
K_G=\sum_{T\subset G}z_{d_T}(3u_T-h_G(T)).
$$

For degrees one and two, allocating $3u_T$ per grid gives exactly the full allowance of the line. Thus $\sum_G K_G=2L_1+L_2$. Equations (1) and (2) give

$$
\sum_p (2\Phi_p-4n_2(p)+2c_p)
\ge 2L_1+L_2+2L_3+2L_4
\ge\sum_G(K_G+V_G). \tag{3}
$$

## 3. Two sums involving red lines

**Three red lines in a triple.** For a parallel triple $S$ with exactly one red line let $i,j$ be the other degrees. Set

$$
D(S)=\begin{cases}
8-i-j & \text{exactly one red line},\\
-24 & \text{three red lines},\\
0 & \text{otherwise}.
\end{cases}
$$

Write $D_G$ for the sum over the two triples. Here $D_G$ is a number, while $D_p$ is a point graph. We have

$$
\sum_G D_G\ge0. \tag{4}
$$

Indeed, each member of an all-red triple is the only red line of its parallel triple in each of its five other grids. The ten lines parallel to it there form five pairs. By the [prism lemma](parallel.md) at most one pair contains a degree-four line, so the sum of degrees is at most $2\cdot4+8\cdot3=32$. The five triples therefore contribute at least $40-32=8$. The three red lines together cover the cost of 24. The colouring lemma prevents double counting.

**Red lines missing a cell.** Let $j(G,p)$ count red lines of $G$ missing $p$. Shifting [the red-line identity (17)](incidence.md) gives

$$
\sum_G\sum_{p\in G}j(G,p)(e_p-9)
=\sum_p r_p(g+e_p-108). \tag{5}
$$

To check the constant, a grid on $p$ contains four of its neighbours and any other grid contains one, so $\sum_{q\sim p}e_q=g+3e_p$. Sum over the three points of a red line $T$ and subtract the two contributions of each point on the line. The exterior neighbours are exactly the six remaining points in each of the six grids on $T$, without repetition. Thus

$$
\sum_{G\supset T}\sum_{q\in G\setminus T}(e_q-9)
=3g+\sum_{p\in T}e_p-36\cdot9
=\sum_{p\in T}(g+e_p-108).
$$

Summing over red lines gives (5).

## 4. One weight table for two local inequalities

Give a weight to each $p\in G$. If its row and column have degrees $i,j$, the number of edges disjoint from the corresponding point graph edge is $k=e_p+1-i-j$. This is at most the ten possible edges on the remaining five vertices. Use $w(i,j,k)$ from the [table](grid105.txt). Each line gives $\min(i,j),\max(i,j)$ and eleven integers for $k=0,\ldots,10$. Write $W_p$ and $W_G$ for the sums at a point and in a grid. Both totals count the same incidences.

Section 5 verifies

$$
40e_p+2\Phi_p-4n_2(p)+2c_p-2r_p(e_p-2)-W_p\le385, \tag{6}
$$

$$
W_G+2\sum_{p\in G} j(G,p)(e_p-9)+8D_G\le K_G+V_G. \tag{7}
$$

To see why these suffice, sum (6), substitute (3), and apply (7), (4) and (5). We get

$$
\begin{aligned}
99\cdot385
&\ge360g+\sum_G(K_G+V_G-W_G)-2\sum_p r_p(e_p-2)\\
&\ge360g+2\sum_p r_p(g+e_p-108)-2\sum_p r_p(e_p-2)\\
&=360g+6R(g-106).
\end{aligned}
$$

For $g\ge106$ the right side is at least $38160$ and the left side is only $38115$. Equivalently,

$$
\boxed{(360+6R)(106-g)\ge45.}
$$

This proves $g\le105$. $\square$

## 5. Two integer checks

**Points.** [Python](grid105.py) fixes the degrees in nondecreasing order, [chooses forward neighbours successively](double_hits.py) and uses

$$
m_p=\binom{e_p}{2}-\sum_{T\ni p}\binom{d_T}{2}.
$$

Restore labels using the degree multiplicities. [C++20](grid105.cpp) goes through all $2^{21}$ edge sets and counts disjoint edges at each edge. The sum of these values of $k$ is $2m_p$. The two restrictions leave 11,657 point graphs in fixed degree order, or 1,106,813 with labels. Of the latter 50,883 are tight in (6).

| $r_p$ | 0 | 1 | 2 | 3 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Maximum left side of (6) | 385 | 385 | 385 | 378 | 112 |

No other $r_p$ occurs.

**Grids.** Write $\alpha_i,\beta_j$ for the row and column degrees, $1\le i,j\le3$. Let $x,y$ count crossings centred at cell $(i,j)$ hitting the other two rows and the other two columns respectively. Check all nonnegative integers with $x+y\le10$. If either other row is red, require $x=0$. If either other column is red, require $y=0$.

Move hits to the left side of (7). Let $\ell_i=\sum_{h\ne i}z_{\alpha_h}$, $t_j=\sum_{h\ne j}z_{\beta_h}$, and let $J_{ij}$ count red lines among the other two rows and the other two columns. Since $e_p=x+y+\alpha_i+\beta_j-1$, the cell contributes at most the following amount for fixed $x$.

$$
F_{ij}(x)=\max_y\bigl(
 w(\alpha_i,\beta_j,x+y)
 +2J_{ij}(x+y+\alpha_i+\beta_j-10)
 +\ell_i x+t_j y\bigr).
$$

In column $j$, consider the three values $x_1,x_2,x_3$ from the three rows. Write $\{i,h,l\}=\{1,2,3\}$. Both kinds of crossings counted at rows $h,l$ hit row $i$ with the tip in column $j$. Thus

$$
x_h+x_l\le12-2\alpha_i.
$$

Maximize $\sum_i F_{ij}(x_i)$ over triples meeting the three inequalities and the red restrictions, then sum the maxima over columns. This relaxes constraints between columns and hence gives an upper bound. Swap rows and columns and repeat. Check that the smaller of the two bounds is at most

$$
3\sum_{T\subset G} z_{d_T}u_T + V_G-8D_G.
$$

For example with rows $222$ and columns $446$, all three column bounds are 24. After transposition all three are 42, so use 72. Here $D_G=V_G=0$ and the right side is also 72. For rows and columns both $466$, each orientation gives $-34+54+54=74$. Each triple contains a degree-four line that cannot be hit, so $V_G=96$ and the right side is 96.

Python enumerates triples per column. There are 35 multisets per parallel triple and hence 630 patterns up to transposition. The bounds are tight for 32 patterns. C++ goes through $5^6=15625$ ordered assignments and fixes the first two counts, using a prefix maximum up to the resulting limit on the third. There are 304 tight ordered assignments. Tightness concerns only the local upper bound and makes no assertion of realizability.

**Reproduction.** Linear and integer programming helped find the weights. Verification needs just the 15 rows and standard libraries. Run either route in this directory.

```sh
python3 -B grid105.py
g++ -std=c++20 -O3 -Wall -Wextra -pedantic grid105.cpp -o check105
./check105
```

The optional `--slacks` counts labeled cases by the difference between the right side and the tested left side. The two sets of 76 point records and 140 grid records agree byte for byte. The programs check the finite inequalities (6) and (7). Equations (1)–(5) and the [parallel triple theorem](parallel.md) are mathematical arguments.

```sh
python3 -B grid105.py --slacks | grep -E '^[PG] ' > python.slacks
./check105 --slacks | grep -E '^[PG] ' > cpp.slacks
cmp python.slacks cpp.slacks
wc -l python.slacks
```
