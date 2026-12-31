# At most eleven grids through a vertex of a putative Conway graph

[中文](README.zh.md) · [Global bound of 96](linebudget.md) · [Global bound of 97](gap.md) · [Global bound of 98](squares.md) · [Cover theorem](cover.md) · [When there are exactly eleven](eleven.md) · [Ten grids](ten.md) · [Nine grids at a vertex on no red line](nine.md) · [Repetition bound](opposite.md) · [Four-line theorem](../clique/README.md) · [Python enumeration](layers.py) · [Adjacency checks](check.py) · [C++20 enumeration](dense.cpp) · [Block checks](blocks.hpp) · [Triangle pairs](../README.md)

**Theorem.** In an $\operatorname{srg}(99,14,1,2)$ let $e_p$ count the induced $3\times3$ rook graphs containing a vertex $p$. Then at every vertex

$$
\boxed{e_p\le 11.}
$$

Call triangles **lines** and these rook graphs **grids**. We use the [four-line theorem](../clique/README.md) and a further finite enumeration. We allow a line on six grids throughout. We assume no symmetry and use no lower bound on the number of triangle pairs.

[Wu and Peng](https://doi.org/10.5281/zenodo.24834119) and their [companion repository, v1.1.0](https://github.com/zxcipo753/conway99-symmetry-free-exclusions/tree/v1.1.0), give $e_p\le13$ and a large computational exclusion of the six-prism case. Our result concerns a single vertex. Summing it alone gives $g\le121$ grids in the graph, weaker than their global bound $g\le108$. A [separate count by columns](../grid107.md) gives $g\le107$, and a [corner lemma with counts by degree](../grid106.md) gives $g\le106$. A [restriction on parallel red lines](../grid105.md) gives $g\le105$. All three arguments are independent of this pointwise bound.

## 1. Twenty-one groups of four corners

Fix $p$. Adjacent vertices have one common neighbour and distinct nonadjacent vertices have two. Hence the fourteen neighbours of $p$ induce seven independent edges. Label the lines at $p$ by $T_0,\ldots,T_6$ and call their other vertices endpoints.

For an unordered pair $e=ij$, pick an endpoint on each of $T_i,T_j$. Besides $p$, the two endpoints have one other common neighbour, called a corner. The four choices give a group $X_e$. A corner misses $p$ and sees exactly the chosen two endpoints among the fourteen. The $21\cdot4=84$ distinct corners exhaust the nonneighbours of $p$.

Let $D_p$ have the seven lines as vertices, adjacent when lying in a common grid. Such a grid must be $T_i\cup T_j\cup X_e$, so $e_p=|E(D_p)|$. Put $F=\overline{D_p}$, also writing $F$ for its edge set. Suppose $e_p\ge12$. Then $|F|\le9$ and every four labels contain an edge of $F$ by the four-line theorem.

## 2. Seven linear equations and two moment conditions

Let $A$ be the adjacency matrix of the full graph, $J$ the all-ones matrix and $h_e$ the indicator of the nine vertices above. Use the [patch vectors](../patch.md)

$$
P=3I-A+J/9,\qquad v_e=Ph_e.
$$

The identities $A^2+A=12I+2J$ and $AJ=14J$ give $P^2=7P$, $AP=-4P$ and $P\mathbf1=0$. All $v_e$ vanish on $p$ and the fourteen endpoints. The five of these vertices in the patch each have four neighbours there, and each remaining endpoint sees just $p$ there. If $e\notin F$, then $v_e=0$ since every external vertex has one neighbour in the grid, as in [Section 1 of the four-line theorem](../clique/README.md).

For $x\in X_e$ put $r_f(x)=v_f(x)$ and let $R_x=(r_f(x))_f$ be a row. Counting the endpoints adjacent to $x$ gives

$$
r_e(x)=2-|N(x)\cap X_e|,\qquad
r_f(x)=1-|e\cap f|-|N(x)\cap X_f|\quad(f\ne e). \tag{1}
$$

For $e\in F$, at most two edges lie inside $X_e$. Arrange the corners in a square according to their two endpoint choices. A diagonal cannot coexist with a side. For example, if $x_{00}$ sees both $x_{01}$ and $x_{11}$, then $x_{00}$ and the endpoint $b_1$ of the second line share $b_0,x_{01},x_{11}$. Four sides would give a grid. It remains to rule out three sides.

With just one side missing, the patch has seventeen edges, giving $\|v_e\|^2=7h_e^\top P h_e=14$. The entries are integers summing to zero, so the positive and negative masses are each at most seven. From $Av_e=-4v_e$, each entry has absolute value at most $7/4$. Thus there are seven entries of each sign, all of magnitude one. Each negative vertex sees at least four positive vertices. Counting common neighbours of positive pairs at negative vertices alone uses at least $7\binom42=42=2\binom72$ places, the entire allowance. But the missing side joins two positive vertices with a further common neighbour of value zero, namely their shared endpoint. See also [Section 1 of the crossing count](../README.md).

It follows that for $e\in F$ the sorted values of $r_e$ on $X_e$ must be

$$
2222,\qquad1122,\qquad1111,\qquad0112,
$$

corresponding to zero edges, one edge, two disjoint edges and two incident edges. In particular $v_e\ne0$. For fixed $i$, the six patches contain every vertex of $T_i$ six times and each exterior neighbour of the line once. Therefore

$$
\sum_{j\ne i}h_{ij}=(A+4I)\mathbf1_{T_i},\qquad
\sum_{j\ne i}v_{ij}=0. \tag{2}
$$

Thus $F$ has no vertex of degree one. Each $R_x$ satisfies the seven equations (2) and is supported on $F$.

Put $\Gamma_{ef}=v_e^\top v_f/7$. Symmetry of $P$ and $P^2=7P$ imply

$$
\Gamma_{ef}=h_e^\top v_f=\sum_{x\in X_e} r_f(x)=\Gamma_{fe},\qquad
\sum_x R_x^\top R_x=7\Gamma. \tag{3}
$$

Only the 84 corners contribute. If $e\notin F$, row $e$ of $\Gamma$ is zero. For $f$ sharing exactly one label with such an $e$, the four $r_f$ entries in (1) are nonpositive and sum to zero, so all vanish.

## 3. From 44 complements to 30,670 tables

Enumerate the graphs $F$ on seven labels with at most nine edges, no degree one and no independent four-set. C++ scans the $2^{21}$ masks and finds 74,385 labelled graphs. It marks full permutation orbits and takes the lexicographically least edge list with degrees in nondecreasing order. Python imposes this degree order first, then permutes within equal degree classes. Both give 44 representatives.

| $e_p$ | 12 | 13 | 14 | 15 |
| --- | ---: | ---: | ---: | ---: |
| Representatives | 30 | 10 | 3 | 1 |

For each representative generate the possible rows $R_x$ in each group. Off its own column, a row has entries in $-4,\ldots,0$ for one shared label and in $-3,\ldots,1$ for no shared label. Apply the zeros in Section 2. Choose an unordered multiset of four rows per group, allowing repetition, and check its own column profile. Ordering them only names the four vertices. Leaving the endpoint assignments open can only enlarge the search.

Group these choices by row sum. Impose symmetry in (3), then complete the required sum of outer products. In each coordinate, prune if the remainder lies outside the interval given by summing the minima and the maxima over the remaining groups.

* C++ assigns integer values in edge order, enforcing each line sum when it reaches the last edge on that label. It checks symmetry and the second moments in all the columns of $F$.
* Python uses rational elimination on (2). There are at most three free columns among the 44 cases. Run each through $-4,\ldots,2$, recover the other entries, and check integrality and bounds. Choose sums on the groups indexed by the free columns, imposing symmetry on the corresponding principal submatrix. The full sums on those groups specify by symmetry the free entries of every group's sum. Write $uB$ for the reconstruction of a row from its free coordinates $u$. The full second moment is $B^\top(\sum u^\top u)B$. Likewise the full first moment matrix is $B^\top H B$ where $H$ is its principal submatrix on the free columns. It suffices to test second moments there.

“First” counts symmetric first moment matrices. “Second” counts those admitting a completion of the second moments. “Tables” counts the resulting choices of 21 multisets. The last two columns refer to Section 4. Each two-digit string names a pair of labels, for example `12` denotes labels 1 and 2.

| Edges of $F$ | First | Second | Tables | Vertex | Block |
| --- | ---: | ---: | ---: | ---: | ---: |
| `12 13 14 23 25 36 45 46 56` | 27 | 7 | 1,060 | 0 | 0 |
| `12 13 24 26 35 36 45 46 56` | 21 | 16 | 17,207 | 395 | 0 |
| `12 15 26 34 35 36 45 46 56` | 18 | 12 | 6,473 | 12 | 0 |
| `12 16 23 26 34 35 45 46 56` | 8 | 6 | 5,922 | 91 | 1 |
| `13 15 24 26 35 36 45 46 56` | 3 | 2 | 8 | 0 | 0 |
| Other 39 representatives | 6 | 0 | 0 | 0 | 0 |
| Total | 83 | 43 | 30,670 | 498 | 1 |

All five complements have precisely one isolated label, 0. Thus $e_p\ge12$ has already forced $e_p=12$ and a unique line on six grids through $p$. We eliminate the remaining cases directly.

## 4. Recovering possible adjacencies

Write $R_e$ for the four rows in $X_e$ and $B_{eh}$ for the $4\times4$ adjacency matrix from $X_e$ to $X_h$. We have $B_{he}=B_{eh}^\top$, with symmetric, zero-diagonal internal blocks. Equation (1) fixes the row sums and, by reversal, the column sums. Since $Av_f=-4v_f$ and all the vectors vanish at the endpoints,

$$
\sum_h B_{eh}R_h=-4R_e. \tag{4}
$$

Python first tests one vertex at a time. If a vertex requires $k$ neighbours in another group, choose any $k$ vertices with positive reverse demand. Use a common internal graph for the four vertices in the group. Reject if no such graph allows each vertex separately to meet (4). This leaves 498 tables. C++ skips this step and applies the following block test to all 30,670 tables.

For each unordered pair of groups, including a group paired with itself, list all binary matrices with the prescribed margins. Fix a vertex. Each incident block provides a set of possible contributions to the sum of neighbouring rows. Choose one from each of the 21 sets to sum to $-4$ times the vertex's row. If a matrix supplies a contribution that no such sum can use, delete the matrix together with its reverse choice. Recheck both incident groups after each reduction until a set is empty or no change occurs.

Store reachable partial sums as sets, then trace back from the target to find which contributions can occur. Every actual matrix has the other blocks of the same graph as a completion at each vertex. Thus no deletion can discard an actual graph. A survivor may still use different completions at different vertices.

C++ generates the $2^{16}$ binary matrices and works with suffix sums. Python builds matrices by rows and uses prefix sums. It groups matrices with the same pair $(B_{eh}R_h,B_{he}R_e)$, which is all (4) can see, and restores all matrices in a surviving class before the final test.

## 5. Two corners in the last table

Just one table remains, in the fourth row of the census. In free columns `45 46 56`, group $X_{12}$ has rows

$$
u,u,w,w,\qquad u=(-1,0,1),\quad w=(-1,1,0).
$$

Let $x,y$ be the two distinct vertices of type $u$. To share a neighbour in another group, both forward row sums must be positive and at least one reverse row sum must be at least two. Including their own group, only the following blocks need inspection. Column sums use the Python row ordering.

| Group | Row sums | Column sums | Original matrices | After Section 4 | Matrices with a shared column for $x,y$ |
| --- | --- | --- | ---: | ---: | ---: |
| `03` | 1111 | 0022 | 6 | 4 | 0 |
| `12` | 1111 | 1111 | 3 | 2 | 0 |
| `45` | 2222 | 2222 | 90 | 16 | 0 |

Both remaining internal perfect matchings join $u$ rows to $w$ rows, so $x,y$ are nonadjacent. In `03` they use different columns among the last two. In `45` their two-element column sets are complementary. Thus they have no common corner neighbour. Neither sees $p$, and their distinct choices of endpoints can agree at most once. This leaves at most one common neighbour, contradicting the required two. $\square$

## 6. Reproduction and table-by-table comparison

First verify the structural input in [Section 5 of the four-line theorem](../clique/README.md). Then run these commands in this directory. Each of the Python 3.10+ and C++20 routes uses just its standard library and generates its own data.

```sh
python3 -B check.py
g++ -std=c++20 -O3 -Wall -Wextra -pedantic dense.cpp -o dense
./dense
```

The optional `--tables` flag prints about 24 MB. Lines beginning with `T ` record the 30,670 tables, with one further `Final table: ` record for the table left by the block test. The first field after the prefix concatenates the edges of $F$ in lexicographic order. The second goes through the 21 groups in lexicographic order, sorts the four full rows inside each group and outputs their entries on $F$ shifted up by four. The human-readable row ordering can differ without changing these records.

```sh
python3 -B check.py --tables > python.log
./dense --tables > cpp.log
grep -E '^(T |Final table:)' python.log | LC_ALL=C sort > python.sorted
grep -E '^(T |Final table:)' cpp.log | LC_ALL=C sort > cpp.sorted
cmp python.sorted cpp.sorted
wc -l python.sorted
sha256sum python.sorted
```

With LF line endings both sorted files agree byte for byte, with 30,671 lines and SHA-256 `47114a4c065e7fdee19beb6bd04aa77c11452744c5d57101e321e47ca01a5a96`. The checksum is for comparing runs. Exhaustiveness follows from the reductions and enumeration above.
