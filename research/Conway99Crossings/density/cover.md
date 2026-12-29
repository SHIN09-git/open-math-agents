# Every vertex lies on a triangle in at most two grids and ten prisms

[中文](cover.zh.md) · [Corner equations](README.md) · [Eleven grids](eleven.md) · [Python](cover.py) · [C++20](cover.cpp) · [First moments](layers.hpp) · [Adjacency tests](blocks.hpp)

In a putative $\operatorname{srg}(99,14,1,2)$ call a triangle a line and an induced $3\times3$ rook graph a grid. Write $d_T$ for the number of grids containing line $T$ and $q(T)$ for the number of induced triangular prisms having $T$ as a triangular face.

**Cover theorem.** Every vertex $p$ lies on a line $T$ satisfying

$$
\boxed{d_T\le2,\qquad q(T)\le10.}
$$

Consequently there are **at least 33** such lines. If there are exactly 33, they partition the vertices into triangles. Indeed, the lines must cover all 99 vertices and each contains only three. The [spread argument](../spread.md) rules out equality and raises the bound to 34. [Counting split pairs](../split.md) gives **at least 36**.

[Wu and Peng](https://doi.org/10.5281/zenodo.24834119), with [companion code v1.1.0](https://github.com/zxcipo753/conway99-symmetry-free-exclusions/tree/v1.1.0), give a lower bound of seven under the same two restrictions, or sixteen if two transverse lines meet. We use their observation that intersecting transverse lines generate a grid. For the pointwise assertion we also use the four-line theorem and the corner equations. Lines on six grids are allowed throughout. We do not use the external computation excluding them.

## 1. An uncovered vertex has only 23 possible point graphs

The three vertices of a line $T$ have disjoint sets of twelve neighbours off the line. These three branches each induce six independent edges, the mate pairs. Any two branches are joined by a perfect matching, as in [the basic count, Section 1](../README.md). Triangles meeting all three branches are precisely the other faces of the prisms counted by $q(T)$. Following the three matchings cyclically gives a permutation of twelve elements with $q(T)$ fixed points. Thus $q(T)=12-a_T$, where $a_T$ counts the inactive vertices per branch. A permutation cannot have exactly eleven fixed points. Call $T$ **transverse** if $q(T)=12$.

Fix $p$ and label the seven lines through it $T_0,\ldots,T_6$. The two vertices of each line besides $p$ are its endpoints, distinguished by signs. Pick an endpoint on each of $T_i,T_j$. Their second common neighbour besides $p$ is a corner. The four choices give the four corners of $X_{ij}$ in a $2\times2$ array. The 21 groups partition the 84 non-neighbours of $p$.

If $T_t$ is transverse, the two corners of $X_{ti}$ using the same $i$ endpoint are adjacent. That endpoint is in the branch at $p$, the corners are its images in the other two branches, and transversality closes the triangle. In particular, two transverse lines through $p$ give all four sides of their array, hence a grid.

In the point graph $D_p$ on the seven labels, join two lines if they belong to a grid together. Label $i$ has degree $d_i=d_{T_i}$. Write $e_p$ for the edge count. Call a label low if its degree is at most two and high otherwise. Suppose $p$ is uncovered. Every low label must be transverse, so the low labels form a clique.

* By the [vertex bound](README.md) and [its equality case](eleven.md), $e_p\le11$, with a degree-six label if equality holds. If all labels were high, $2e_p\ge21$ would force $e_p=11$ and then $2e_p\ge6+6\cdot3=24$.
* At most three labels can be low. If three are low their degrees are exhausted within the clique. The remaining four vertices must form a clique to reach degree three, contrary to the [four-line theorem](../clique/README.md).
* One low label gives $2e_p\ge18$. Two low labels are adjacent and give $2e_p\ge2+5\cdot3=17$. Thus $9\le e_p\le11$.

Exclude degree five and four-cliques, require a degree-six label if $e_p=11$, and impose the clique condition on low labels. There are 33,019 labelled graphs and 23 isomorphism classes, of which $4,17,2$ have $9,10,11$ edges respectively. Order the degrees of $D_p$ nondecreasingly, then minimize its edge list lexicographically among permutations preserving the degree order. Below we list the edges of its complement $F$. **Label 0 is always low.**

## 2. How transversality restricts the neighbours of a corner

Use the [corner equations (1)–(4)](README.md). At $z\in X_h$ let the row $R_z=(r_f)_f$ encode $n_{zf}=|N(z)\cap X_f|$ by

$$
r_f=
\begin{cases}
2-n_{zh},& f=h,\\
1-|h\cap f|-n_{zf},&f\ne h.
\end{cases}
\qquad
r_f=0\ (f\notin F),\qquad \sum_{f\ni i} r_f=0\ (0\le i\le6).
\tag{1}
$$

For $h\in F$, $X_h$ has at most two internal edges. The four own-column values $r_h$ in sorted order are among $2222,1122,1111,0112$. Diagonals cannot coexist with sides. See [the vertex bound, Section 2](README.md).

For every low label $t$ we impose three more necessary conditions.

1. For $t\in h\in F$ we have $r_h=1$. Section 1 already gives two disjoint edges.
2. For $t\notin h$ we have $r_{tk}\ge-1$ for all $k\ne t$. In $X_{tk}$ each $k$ endpoint gives a pair of adjacent corners with that endpoint as their unique common neighbour. Thus $z$ sees at most one in each pair. If $k\in h$, then $z$ sees one of the two endpoints, so it cannot see either member of the pair at that endpoint. Otherwise an edge would belong to two triangles. Hence $z$ sees at most one corner in $X_{tk}$ in this case. Apply (1).
3. For $h=ij\in F$ and $t\notin h$ we have
   $$
   -r_{ti}-r_{tj}\le r_h. \tag{2}
   $$
   The corner $z$ and the unchosen $i$ endpoint have two common neighbours. One is the chosen $i$ endpoint. The other is the unique corner adjacent to $z$ using the opposite $i$ sign. The same holds for $j$. By part 2 each neighbour in $X_{ti}$ uses the opposite $i$ sign, and each neighbour in $X_{tj}$ uses the opposite $j$ sign. Each internal neighbour changes at least one sign. There are only two changes available, of which at least $2-r_h$ go to internal neighbours, proving (2).

## 3. Two matchings at a high label

Let $h=ij\in F$ with $i,j$ high. Write $x,y$ for the numbers of internal edges of $X_h$ preserving the $i,j$ sign respectively. We first link these numbers across groups and then check each array separately.

Fix $i$. For the line $T_i$, consider the two matchings from the branch at $p$ to the other branches. Its six mate pairs are the endpoint pairs of the $T_j$. Exactly $x$ of the two matchings send pair $j$ to a mate pair, since the two images use the same $i$ sign. If $ij$ is a grid edge or $j$ is low, both matchings preserve this pair.

Let $b_i$ count the high neighbours of $i$ in $F$. After the pairs just described, $b_i$ pairs remain.

* If $b_i=1$, the last pair must also be preserved. Set $c_i=2$.
* If $b_i=2$, each matching preserves both remaining pairs or neither. Let $c_i\in\{0,1,2\}$ be the common number of preservations for each pair.
* If $b_i=0$ or $b_i\ge3$, impose no further restriction and set $c_i=-1$.

Require $x=c_i$ whenever $c_i\ge0$, and similarly for $y,c_j$. Use $t=0$ for one more check. At a corner with $r_h=1$ and $r_{0i}<0$, the unique internal edge must preserve the $i$ sign. The change of $i$ sign has already occurred in $X_{0i}$. The analogous statement holds for $j$.

Python tries the assignments of signs to the four corners and enumerates internal graphs with at most two edges. C++ uses a count. Write $\ell=4-\sum_{z\in X_h}r_h(z)/2$ for the number of internal edges, $s$ for the number of corners with $r_h=0$, and $u_i$ for the number with $r_h=1$ and $r_{0i}<0$. Define $u_j$ similarly. Try $0\le x,y\le2$ subject to

$$
x+y\in\{0,\ell\},\qquad [x=y=1]=s,\qquad
u_i\le 2x-s,\quad u_j\le 2y-s. \tag{3}
$$

The first test separates diagonals from sides. Two perpendicular sides necessarily meet, and two incident edges must be perpendicular sides. Their common endpoint contributes to neither $u_i$ nor $u_j$, hence the subtraction of $s$ in both bounds. At least one placement must be possible. A [small separate check](cover_sides.py) tries the nine pairs $(x,y)$ on all 134 multisets of four own-column values and sign indicators obeying (2) and the profiles. Direct placement and (3) accept the same 132 of 1,206 trials.

## 4. Enumeration and exclusion

Choose an unordered multiset of four rows per group, forming a matrix $R_h$. The [corner equations](README.md) give

$$
\Gamma_{hf}=\sum_{z\in X_h}r_f(z),\qquad
\Gamma=\Gamma^\top,\qquad \sum_h R_h^\top R_h=7\Gamma. \tag{4}
$$

Grid columns and hence the corresponding rows vanish. Apply Section 2 and count all symmetric $\Gamma$ as first moments. Among automorphisms of $D_p$ fixing 0, minimize the upper triangle of $\Gamma$ on $F$ lexicographically in row order, then minimize $(c_0,\ldots,c_6)$ under the stabilizer of $\Gamma$. This preserves the transverse line used in Section 3.

For each such $(\Gamma,c)$, apply Section 3 and enumerate the tables satisfying (4). The second count is the number of these pairs giving at least one table. Tables with different $c$ are counted separately. There is no further quotient on tables.

At every $z\in X_h$ we must also have

$$
\sum_f\sum_{w\in N(z)\cap X_f} R_w=-4R_z. \tag{5}
$$

The vertex test treats each $z$ separately. In $X_f$ choose $n_{zf}$ distinct neighbours $w$ with $n_{wh}>0$ and $w\ne z$, subject to (5). The block test uses a zero-one matrix with the specified margins for each pair of groups and its transpose in the reverse direction. An internal matrix is symmetric with zero diagonal. If a matrix gives a contribution at a corner incompatible with (5) for every choice at the other groups, discard it and its reverse. Repeat to an empty domain or until no change occurs. See [the vertex bound, Section 4](README.md).

| Edges of $F$ | First | Second | Tables | Vertex | Block |
| --- | ---: | ---: | ---: | ---: | ---: |
| `01 02 03 04 05 06 15 16 24 26 34 35` | 141 | 11 | 166,686 | 468 | 0 |
| `03 04 05 06 12 15 16 23 24 36 45` | 1,539 | 122 | 2,780,841 | 0 | 0 |
| `02 03 04 05 06 14 15 16 23 25 34` | 129 | 2 | 108 | 0 | 0 |
| `02 03 04 05 06 13 14 15 24 25 36` | 71 | 2 | 2,880 | 0 | 0 |
| `01 02 03 04 05 15 16 24 26 34 35` | 32 | 6 | 1,671 | 7 | 0 |
| `01 02 03 04 05 14 15 23 25 34` | 113 | 12 | 9,894 | 856 | 0 |
| Other 17 representatives | 594 | 0 | 0 | 0 | 0 |
| Total | 2,619 | 155 | 2,962,080 | 1,331 | 0 |

A genuine graph supplies rows and adjacency matrices passing every necessary condition. No table passes the block test. This rules out an uncovered $p$. $\square$

## 5. Reproduction

First check the [four-line theorem](../clique/README.md), [vertex bound](README.md) and [eleven-grid case](eleven.md). For the present step run either of the following routes from this directory. Both use only the standard library and print counts by default.

```sh
python3 -B cover_sides.py
python3 -B cover.py
g++ -std=c++20 -O3 -Wall -Wextra -pedantic cover.cpp -o cover
./cover
```

C++ visits all $2^{21}$ masks and fills a corner row one column at a time. Python first orders degrees, permutes within degree classes and checks the labelled total by orbit sizes. Rational elimination recovers full corner rows from free columns. Equal second moments on free columns give equal full second moments, as in [the basic enumeration, Section 3](README.md).

Both programs test the entire upper triangle in (4) and also sums of squares of sums and differences of pairs of columns. Once a choice is fixed, each residual must lie between the sums of minima and maxima for the remaining groups. C++ caches a failure only if there is no completion of the second moments. Vertex or block failure cannot justify skipping another prefix. Python packs the interval tests in radix $2^{14}$. Since $|r_f|\le4$, each term has absolute value at most $8^2$ and the difference of a residual and a bound has magnitude at most $84\cdot64+7\cdot64=5824$. Adding $8192$ makes the top bit indicate nonnegativity with no inter-digit carry or borrow. The vertex test reuses the [eight-bit encoding](ten.md).

The optional `--tables` prints the census per complement (`F`), all tables (`T`), and those passing the vertex test (`V`). A table record gives $F$, the seven digits $1+c_i$, then the [standard encoding](README.md) with the four rows in each group sorted lexicographically. The following Bash commands compare the records. Allow about 12 GB of free space in the working directory for sorting. The default verification needs no log files.

```sh
set -e
set -o pipefail
mkdir -p cover-check
export TMPDIR="$PWD/cover-check"
python3 -B cover.py --tables | grep -E '^(F |T |V )' | LC_ALL=C sort > cover-check/python.sorted
./cover --tables | grep -E '^(F |T |V )' | LC_ALL=C sort > cover-check/cpp.sorted
cmp cover-check/python.sorted cover-check/cpp.sorted
wc -lc cover-check/python.sorted
sha256sum cover-check/python.sorted
```

Using LF line endings the two sorted files are byte-identical, with 2,963,434 records, 2,852,399,293 bytes and SHA-256 `37f995955fc997482d7994f52a1e5c3716a5b0e2bbeb092b49e9ad71d9d8e583`.
