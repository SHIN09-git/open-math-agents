# At most 106 grids in a putative Conway graph, allowing red lines

[中文](grid106.zh.md) · [Corner lemma](density/opposite.md) · [Integer tables](grid106/) · [Python](grid106.py) · [C++20](grid106.cpp) · [Index](README.md) · [105 for any number of red lines](grid105.md)

A [later argument](grid105.md) gives 105 for all red counts. The argument here retains the corner lemma, the involution and a separate count of red intersections.

**Theorem.** In an $\operatorname{srg}(99,14,1,2)$ call triangles lines and induced $3\times3$ rook graphs grids. Call a line red if it belongs to six grids. The total number $g$ of grids satisfies

$$
\boxed{g\le106.}
$$

**If there are at most two red lines, then $g\le105$.** Thus 106 grids require at least three red lines. The argument is independent of the four-line theorem, the pointwise grid bound and any external exclusion of red lines. The case of at most two red lines also avoids the corner enumeration. With no red lines a [shorter argument](double_hits.md) needs only nine degree sequences. [Wu and Peng](https://doi.org/10.5281/zenodo.24834119) and their [companion code](https://github.com/zxcipo753/conway99-symmetry-free-exclusions/tree/v1.1.0) report a bound of 108 and the exclusion of red lines. Their six-prism computation has not been rerun here.

The step from [107](grid107.md) to 106 has two parts. In the ordinary case, lower the repetition limit from twelve to ten for one point graph and separate the unused hits by line degree. If a grid has at least two red rows and two red columns, first retain the bound of 107, then show that equality would force an impossible automorphism.

## 1. Unused hits on lines of degree two

We use [Sections 1 and 3 of the basic count](README.md) and [Sections 1–3 of the repeated-tip argument](double_hits.md). The graph $D_p$ joins two of the seven lines through $p$ when they share a grid. Each edge gives a unique grid. The number $d_T$ of grids on a line $T$ equals its degree at each of its three points. Put

$$
d_T\in\{0,1,2,3,4,6\},\qquad u_T=12-2d_T.
$$

Degree five is impossible. Nonadjacent vertices of degree four have no common nonneighbour among the other five vertices. These are the only two restrictions on the seven-vertex graphs in the check. Write $e_p$ for the edge count, $m_p$ for the number of unordered disjoint edge pairs, $n_2(p),r_p$ for the numbers of vertices of degrees two and six, and $c_p$ for the number of nonedges with at least two common neighbours. With $R$ red lines,

$$
\sum_p e_p=9g,\qquad \sum_p r_p=3R.
$$

Two disjoint edges of $D_p$ give two grids meeting only at $p$, a crossing. Fix one [choice per crossing](grid107.md). In each grid it hits the two rows or the two columns missing $p$. Each hit line has exactly two edges to its partner line on the other side. The point missed by these edges is the tip. If two rows are hit, the tips are in the column of $p$, and conversely for columns.

Write $h(T,q)$ for the total hits on $T$ at tip $q$ and $h_G(T)$ for the hits in one grid $G$ over all three tips. There are at most $u_T$ possible partner lines per tip. A given pair can occur at most twice and both grids must change for the second occurrence. Thus there are at most $u_T$ hits per tip in a single grid and $h(T,q)\le\min(2,d_T)u_T$. In particular a red line cannot be hit.

Group unused hits by degree, writing

$$
\begin{aligned}
L_d&=\sum_{T:\,d_T=d}\left(3\min(2,d)u_T-\sum_{G\supset T}h_G(T)\right)\ge0,\\
\Phi_p&=\sum_{T\ni p}\min(2,d_T)u_T-4m_p,\qquad
L=\sum_p\Phi_p=\sum_{d>0}L_d.
\end{aligned}
$$

The last equality counts four hits per crossing. We have $L_0=0$. Individual $\Phi_p$ can be negative.

For $d_T=2$ and $q\in T$, charge a repetition to $p$ if two distinct lines $U,V$ through the opposite tip $p$ have each been selected twice with $T$ at these tips. Write $b(T,q)$ and $B_p$ for the respective counts at $(T,q)$ and $p$. Count at most once per triple $(T,q,p)$. By [Section 2 of the repeated-tip argument](double_hits.md), $h(T,q)\le12+b(T,q)$ and $B_p\le2c_p$. The unused hits at this degree-two tip number at least $16-12-b(T,q)$. In particular

$$
L_2\ge4\sum_p n_2(p)-\sum_p B_p. \tag{1}
$$

We use two bounds of the form $B_p\le2\bar c_p$. The first takes $\bar c_p=c_p$. The second takes $\bar c_p=c_p-\delta_p$, where $\delta_p$ is 1 for degree sequence $2222446$ and 0 otherwise. This is the [ten-repetition lemma](density/opposite.md).

## 2. Summing two local inequalities

For $p\in G$ let $i,j$ be the degrees of the row and column through $p$. Exactly $k=e_p+1-i-j$ grids cross $G$ at $p$, counting edges disjoint from the specified edge in $D_p$. Thus $0\le k\le10$. Assign this incidence a symmetric integer weight $w(i,j,k)$. Write $W_p$ and $W_G$ for the sums at a point and in a grid, so $\sum_p W_p=\sum_G W_G$.

Count the red lines in each parallel triple of $G$ containing at least two red lines. Let $C_G$ be the total so counted. By the [colouring lemma](colour.md), $\sum_G C_G\le R$. Put

$$
a(d)=3\min(2,d)(12-2d)/d\qquad(d>0).
$$

For $d=1,2,3,4,6$ this gives $30,24,12,6,0$ respectively. Allocating $a(d_T)$ to each grid on $T$ recovers its total allowance.

Let $J$ count points on exactly two red lines. Write brackets for the indicator of a condition, so $J=\sum_p[r_p=2]$. Each of these points uses two red incidences and specifies a distinct pair of intersecting red lines. Therefore

$$
J\le\min\left(\left\lfloor3R/2\right\rfloor,\binom R2\right).
$$

Section 5 checks the next two inequalities with integers.

$$
\alpha e_p+b\Phi_p+c\bigl(\Phi_p-4n_2(p)+2\bar c_p\bigr)
+(\rho-\sigma)r_p-\nu[r_p=2]-W_p\le\beta, \tag{2}
$$

$$
W_G\le3\rho C_G+\sum_{T\subset G}z_{d_T}\bigl(a(d_T)-h_G(T)\bigr). \tag{3}
$$

| Table | $\bar c_p$ | $\alpha$ | $\beta$ | $b$ | $c$ | $\rho$ | $\sigma$ | $\nu$ | $(z_1,z_2,z_3,z_4,z_6)$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| [S](grid106/small_cells.txt) | $c_p$ | 80 | 768 | 2 | 2 | 0 | 40 | 32 | $(2,2,0,0,0)$ |
| [B](grid106/bound_cells.txt) | $c_p-\delta_p$ | 100000 | 972693 | 1597 | 3506 | 7840 | 0 | 0 | $(5103,1597,0,790,0)$ |

S applies to every grid. In B, (3) requires that the grid does not have both at least two red rows and at least two red columns. An individual difference in (3) can be negative, but the sum of all such differences at degree $d$ is $L_d$. Both tables have $z_2=b$ and $0\le z_d\le b+c$. Whenever the chosen table applies throughout, sum (2) and use (3) to bound $\sum_G W_G$ from above. This gives

$$
\begin{aligned}
99\beta &\ge 9\alpha g-3\sigma R-\nu J
+c\left(L_2-4\sum_p n_2(p)+2\sum_p\bar c_p\right)
+\sum_{d>0,\ d\ne2}(b+c-z_d)L_d\\
&\ge 9\alpha g-3\sigma R-\nu J+c\sum_p(2\bar c_p-B_p)\\
&\ge 9\alpha g-3\sigma R-\nu J.
\end{aligned} \tag{4}
$$

The second step uses (1). Since $c>0$, equality between the two ends requires $B_p=2\bar c_p$ at every point.

## 3. The global count and the remaining equality

Apply S, which is always valid. Equation (4) gives

$$
\boxed{720g\le76032+120R+32J\le76032+168R.} \tag{5}
$$

If $R\le2$, then $J\le1$. The middle expression in (5) is at most $76304$, less than $720\cdot106=76320$. Thus at most two red lines imply $g\le105$. This implication needs only the basic bound $B_p\le2c_p$.

Now allow any number of red lines. If B applies throughout, (4) gives

$$
100000g\le11\cdot972693=10699623<10700000,
$$

so $g\le106$.

Otherwise a grid $G$ has at least two red rows and at least two red columns. Any crossing would hit a red line, so nothing crosses $G$. By the [lemma in Section 2 of the 107 bound](grid107.md), this and the colouring lemma force all red lines to lie in $G$. Thus $R\le6$. Apply (5) to get

$$
720g\le76032+168R\le77040=720\cdot107.
$$

If $g=107$, then $R=6$, all six lines of $G$ are red and $B_p=2c_p$ at every point. We rule out this equality next.

## 4. Equality at an all-red grid forces an involution

Fix $p\in G$. In $D_p$ the row and column of $G$ are adjacent to every other line. The five remaining lines are pairwise nonadjacent since nothing crosses $G$. Thus $c_p=\binom52=10$ and $B_p=20$.

A repetition at $p$ uses two of these five lines $U,V$. Their two common neighbours are the row and column of $G$, with one crossing centre on each. The common neighbour $q$ of these centres other than $p$ must be one of the four points of $G$ in a different row and column from $p$. There are at most five degree-two lines $T$ through $q$. Each triple $(T,q,p)$ counts at most once, so **all $4\cdot5=20$ choices occur**.

Every point outside $G$ has a unique neighbour in $G$. Let $F_p$ be the ten points with that neighbour $p$. The five lines through $p$ outside the grid partition $F_p$ into five pairs of mates. Let $S$ fix the nine grid points and interchange all mates in all $F_p$. We verify that $S$ preserves adjacency.

- Within $F_p$ the only edges are the five mate edges. Edges inside $G$ and from $G$ to its exterior are also preserved.
- Suppose $p,q$ are adjacent in $G$. For $x\in F_q$, one of its two common neighbours with $p$ is $q$ and the other lies in $F_p$. By symmetry the edges between these sets form a perfect matching. The red line containing $pq$ spans a grid with each of the five exterior lines through $q$. In this grid a pair of mates on the $q$ side is matched to a pair of mates on the $p$ side. Interchanging mates on both sides preserves these edges.
- Suppose $p,q$ are nonadjacent in $G$. Both common neighbours of $x\in F_q$ and $p$ lie in $F_p$. Take $T$ containing $qx$. As all twenty choices occur, there exist $U,V$ giving repetitions with $T$ as above. Each of the two line pairs gives a matching of the mates on $T$ to the mates on $U$ or on $V$. This exhausts both neighbours in $F_p$ of each exterior point of $T$. These edges are again preserved under the simultaneous interchange.

Hence $S$ is an automorphism. Write $S$ also for its permutation matrix and $A$ for the adjacency matrix. Then $\operatorname{tr}S=9$ and $\operatorname{tr}(SA)=90$, since each exterior point moves to a neighbour. By $A^2+A=12I+2\mathbf1\mathbf1^\top$ the only possible eigenvalues on the orthogonal complement of the constants are $3,-4$. As $S$ commutes with $A$ and $S^2=I$, its traces $x,y$ on these two eigenspaces are integers. Removing the constant contribution gives

$$
x+y=8,\qquad 3x-4y=76.
$$

This yields $7x=108$, a contradiction. $\square$

## 5. Verifying the integer inequalities

**Points.** In the cell files [S](grid106/small_cells.txt) and [B](grid106/bound_cells.txt) each line gives $\min(i,j),\max(i,j)$ and eleven weights for $k=0,\ldots,10$. Python fixes the degrees in nondecreasing order, [chooses neighbours successively](double_hits.py) and uses $m_p=\binom{e_p}2-\sum_{T\ni p}\binom{d_T}2$. The two restrictions of Section 1 leave 11,657 graphs in this order. Restoring labels using degree multiplicities gives the same counts as the C++ loop over all $2^{21}$ edge sets. C++ counts disjoint edges directly at each edge, giving $2m_p$ in total.

For S, omit $-\sigma r_p-\nu[r_p=2]$ in (2) and subtract $\beta$ from the left side. Grouping these differences by the number of red lines explains why intersections are counted separately.

| $r_p$ | 0 | 1 | 2 | 3 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Maximum difference | 0 | 40 | 112 | 72 | −768 |
| $\sigma r_p+\nu[r_p=2]$ | 0 | 40 | 112 | 120 | 280 |

No other $r_p$ occurs among the point graphs tested.

**Grids.** Move the hits in (3) to the left. Each hit contributes $z_{d_T}$. For every directional tip $(T,q)$ take a nonnegative integer $\lambda(T,q)$. Change the contribution per hit to $z_{d_T}-\lambda(T,q)$ and add back $\lambda(T,q)u_T$ once. This gives an upper bound since there are at most $u_T$ hits at that tip in this grid. There are eighteen terms to add back, one row tip and one column tip per cell.

Maximize independently at each cell. Let $x$ crossings centred there hit the other two rows, and $y$ hit the other two columns. Take nonnegative integers $x,y$ with $x+y\le10$. Require $x=0$ if either other row is red and $y=0$ if either other column is red. Let $s$ sum $z-\lambda$ on the two target rows in the current column, and $t$ on the two target columns in the current row. Take

$$
\max_{x,y}\bigl(w(i,j,x+y)+sx+ty\bigr).
$$

Check that the nine maxima plus the eighteen terms above are at most $3\rho C_G+\sum_{T\subset G} z_{d_T}a(d_T)$. C++ tries every split. At fixed $k=x+y$, Python assigns all $k$ crossings to the allowed direction with the better coefficient by linearity. If both directions are forbidden only $k=0$ is allowed.

**Tip files.** Sort row and column degrees separately and put the lexicographically smaller triple first, breaking ties either way. The [107 entries for S](grid106/small_tips.txt) and [471 for B](grid106/bound_tips.txt) give these two triples, the side (0 for the first, 1 for the second), the degree of the line, the transverse degree and $\lambda$. Count repeated degrees with multiplicity. Unlisted values are zero in both tables.

For example the first entry `111 222 0 1 2 820` in B assigns $\lambda=820$ to every row tip when all rows have degree one and all columns degree two. The column tips have price zero. Thus $s=2(5103-820)=8566$ and $t=2\cdot1597=3194$. Each maximum occurs at $(x,y)=(10,0)$ and equals $85660-30055=55605$. We get

$$
9(55605+820\cdot10)=574245
\le 3(5103\cdot30+1597\cdot24)=574254.
$$

The slack 9 here is the smallest in the grid check for B.

| Table | Labeled point graphs | Tight in (2) | Grid patterns | Ordered assignments | Tight ordered grid bounds | Minimum grid slack |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| S | 1,106,813 | 35,091 | 630 | 15,625 | 2,081 | 0 |
| B | 1,106,813 | 105 | 615 | 15,456 | 0 | 9 |

There are 35 multisets of degrees per parallel triple, giving 630 patterns up to exchange of rows and columns. B omits the 15 patterns treated separately in Section 3, accounting for 169 ordered assignments. Tightness concerns only the bounds tested and makes no assertion of realizability.

Linear and integer programming helped find the weights. Verification needs only the standard libraries and the text files in this repository. Run either route in this directory. The first step checks the [corner lemma](density/opposite.md) and the second checks the two local inequalities. Only the second step is needed for the case of at most two red lines. The graph reductions and the construction in Section 4 are mathematical arguments.

```sh
python3 -B density/opposite.py
python3 -B grid106.py
```

```sh
g++ -std=c++20 -O3 -Wall -Wextra -pedantic density/dense.cpp -o dense
./dense --opposite
g++ -std=c++20 -O3 -Wall -Wextra -pedantic grid106.cpp -o check106
./check106
```
