# On a line contained in no grid, each vertex lies on at most nine grids

[中文](ten.zh.md) · [Equations](README.md) · [Eleven grids](eleven.md) · [Python](ten.py) · [C++20](dense.cpp) · [17 selected complements](ten.txt)

**Theorem.** In a putative $\operatorname{srg}(99,14,1,2)$ call a triangle a line and an induced $3\times3$ rook graph a grid. Write $d_T$ for the number of grids containing a line $T$, and $e_p$ for the number containing a vertex $p$. Then

$$
\boxed{\quad p\in T,\quad d_T=0\quad\Longrightarrow\quad e_p\le9.\quad}
$$

A red line, one with $d_L=6$, shares a grid with each of the six other lines through each of its vertices. This rules out a red line through $p$ under the hypothesis. By the [vertex bound](README.md) and the [eleven-grid case](eleven.md), $e_p\le10$. It remains to treat ten grids through $p$ with no red line through $p$. The calculation below also restricts other configurations of such vertices. Red lines elsewhere in the graph are allowed.

## 1. Five complements suffice

Form the graph $D_p$ on the seven lines through $p$ by joining two that share a grid. It has $e_p$ edges and degrees $d_T$. Assume $e_p=10$ with no red line through $p$. The complement $F$ has eleven edges, no degree one by [equation (2)](README.md), and no degree zero since there is no red line at $p$. Every four labels span an edge in $F$ by the [four-line theorem](../clique/README.md).

There are 203,385 labelled graphs satisfying these conditions. In each class choose the lexicographically least edge list among labellings of nondecreasing degree. Of 75 representatives, five have a vertex of degree six in $F$, equivalently an isolated vertex in $D_p$. Each two digits denote an edge on the labels 0 to 6.

| Edges of $F$ | First | Tables | Vertex | Block |
| --- | ---: | ---: | ---: | ---: |
| `02 06 12 16 26 34 35 36 45 46 56` | 0 | 0 | 0 | 0 |
| `01 06 16 25 26 34 35 36 45 46 56` | 0 | 0 | 0 | 0 |
| `01 06 16 23 24 26 35 36 45 46 56` | 0 | 0 | 0 | 0 |
| `02 06 13 16 24 26 35 36 45 46 56` | 9 | 336 | 0 | 0 |
| `03 06 14 16 25 26 35 36 45 46 56` | 9 | 102,483 | 420 | 0 |

## 2. Rejecting a table

We use [Sections 1–4 of the vertex bound](README.md). Each pair $h$ gives four corners $X_h$. Write $R_x$ for the integral row at $x\in X_h$ on the eleven columns $f\in F$, extended by zeros on the others. If $n_{xf}$ counts neighbours of $x$ in $X_f$, we require

$$
n_{xf}=\begin{cases}
2-R_x(f)&h=f,\\
1-|h\cap f|-R_x(f)&h\ne f,
\end{cases}
\qquad
\sum_{f\ni i} R_x(f)=0\quad(0\le i\le6).
$$

List all unordered multisets of four rows for each group as in [equations (1)–(3)](README.md). For $h\in F$ the sorted entries in its own column must be $2222,1122,1111$ or $0112$. For $h\notin F$ the four rows must sum to zero. With $R_h$ the matrix of these four rows, on all 21 columns define and require

$$
\Gamma_{hf}=\sum_{x\in X_h}R_x(f),\qquad
\Gamma=\Gamma^\top,\qquad \sum_h R_h^\top R_h=7\Gamma.
$$

“First” counts symmetric matrices attainable as group sums. “Second” counts those that admit the required sum of outer products. A table chooses a multiset at each group satisfying both moment conditions. For each upper triangular entry, the remainder required must lie between the sums of group minima and group maxima over all unassigned groups.

At each corner a table must also satisfy

$$
\sum_f\sum_{y\in N(x)\cap X_f}R_y=-4R_x.
$$

* The vertex test chooses the neighbours of $x\in X_h$ independently for each $x$. From $X_f$ take $n_{xf}$ distinct corners $y$ with $n_{yh}>0$ and $y\ne x$. Reject a table if no such choices attain the sum. Even neighbours in the same group are chosen independently for different corners.
* The block test uses a binary matrix with the given margins and its transpose for each pair of groups. Diagonal blocks are symmetric with zero diagonal. If a matrix contributes a term to one row that cannot be completed by the remaining blocks, remove it and its reverse. Repeat until some block has no candidates or the sets stop changing.

An actual graph supplies valid choices throughout. All 420 tables in the last row entering the block test fail. This excludes every isolated vertex of $D_p$ and proves the theorem. $\square$

## 3. More excluded classes

There are 69,509 first moments over all 75 representatives. Thirteen representatives admit none. We tested 17 more through the block test. None survived. For the other 45 the check here stops at the first moments and leaves realizability open. The second column gives the degrees in $D_p$.

| Edges of $F$ | Degrees | First | Second | Tables | Vertex |
| --- | --- | ---: | ---: | ---: | ---: |
| `01 02 03 12 16 26 34 35 45 46 56` | `2333333` | 511 | 3 | 3,216 | 0 |
| `01 02 12 15 26 34 35 36 45 46 56` | `2233334` | 260 | 41 | 23,052 | 0 |
| `01 02 12 16 26 34 35 36 45 46 56` | `1333334` | 75 | 51 | 70,086 | 0 |
| `01 02 13 14 25 26 35 36 45 46 56` | `2233334` | 3,930 | 0 | 0 | 0 |
| `01 04 15 24 25 26 34 35 36 46 56` | `2223344` | 2,352 | 0 | 0 | 0 |
| `01 05 12 15 23 26 34 36 45 46 56` | `2233334` | 218 | 105 | 571,815 | 1 |
| `01 05 15 16 23 24 26 35 36 45 46` | `2233334` | 365 | 0 | 0 | 0 |
| `01 06 12 16 23 24 35 36 45 46 56` | `1333334` | 447 | 47 | 820,799 | 0 |
| `01 06 12 16 23 26 34 35 45 46 56` | `1333334` | 46 | 2 | 1,620 | 0 |
| `02 04 13 15 24 26 35 36 45 46 56` | `2223344` | 98 | 39 | 69,877 | 0 |
| `02 05 12 16 26 34 35 36 45 46 56` | `1233344` | 112 | 3 | 129 | 0 |
| `02 05 13 16 25 26 34 36 45 46 56` | `1233344` | 9 | 3 | 1,525 | 0 |
| `02 06 13 16 24 25 35 36 45 46 56` | `1233344` | 245 | 94 | 407,276 | 0 |
| `02 06 13 16 24 26 35 36 45 46 56` | `0333344` | 9 | 3 | 336 | 0 |
| `03 04 15 16 25 26 34 36 45 46 56` | `1223444` | 36 | 11 | 19,487 | 0 |
| `03 05 14 16 25 26 35 36 45 46 56` | `1133444` | 9 | 6 | 22,139 | 231 |
| `03 06 14 16 25 26 35 36 45 46 56` | `0233444` | 9 | 6 | 102,483 | 420 |
| Total | | 8,731 | 414 | 2,113,840 | 652 |

For instance, if at least two lines through $p$ lie on just one grid each, the original 75 classes give just two possibilities, both with degrees $1133444$. The row with 22,139 tables removes one. The sole remaining $D_p$ has edges

$$
02,\ 03,\ 04,\ 06,\ 12,\ 13,\ 14,\ 15,\ 23,\ 24.
$$

The ten-edge equality example in the [proof of the bound of 103](../grid103.md) is excluded too. Take the complement of the third row from the bottom, omitting the total, and map $0,1,2,3,4,5,6$ to $4,5,6,3,2,1,0$ respectively. The inequality there holds for a larger family of graphs.

## 4. Consequences at 103 grids

By the [red-line bound](../red_rows.md) there is no red line in this case. Set $t_p=10-e_p\ge0$. Then

$$
\sum_p t_p=990-9\cdot103=63,\qquad
\sum_{q\sim p}t_q=7+3t_p.
$$

Indeed each grid contributes four to $\sum_{q\sim p}e_q$ if it contains $p$, one otherwise. At least 36 vertices therefore lie on ten grids, and each such vertex has at least seven neighbours of this kind. All seven lines at such a vertex lie in grids and its point graph is one of the 45 classes left above.

## 5. Reproduction

Check the premises using the [four-line theorem](../clique/README.md), [vertex bound](README.md) and [eleven-grid case](eleven.md). For this step run either implementation from this directory. Both use only the standard library.

```sh
python3 -B ten.py
g++ -O3 -std=c++20 -Wall -Wextra -pedantic dense.cpp -o dense
./dense --ten
```

C++ visits all $2^{21}$ masks, constructs rows column by column and checks all eleven columns. Python sorts degrees first and uses rational elimination. The free columns determine entire rows and their outer products by the same change of coordinates as in [Section 3 of the vertex bound](README.md). Both check symmetry and all 66 upper triangular entries.

Python packs the 66 entries in radix $2^{13}$. The sum of absolute contributions to one entry over 21 groups is at most $21\cdot4\cdot16=1344$. The absolute target is at most $7\cdot4\cdot4=112$. Adding 4096 to each difference being tested puts it between 0 and 8191, so the high bit detects nonnegativity without interference between digits. The vertex test uses radix 256 on the free columns. Each corner has twelve neighbours among the 84 corners. After moving the target to the left, each coordinate has absolute value at most $12\cdot4+4\cdot4=64$. Reducing modulo 256 from the least significant digit up proves that the packed sum vanishes exactly when all coordinates vanish.

The optional `--tables` emits counts by complement (`F`), every table (`T`), and the subset passing the vertex test (`V`), using the [same encoding](README.md) with eleven columns. Each log is about 2 GB. For an exact comparison run

```sh
python3 -B ten.py --tables > python10.log
./dense --ten --tables > cpp10.log
grep -E '^(F |T |V )' python10.log | LC_ALL=C sort > python10.sorted
grep -E '^(F |T |V )' cpp10.log | LC_ALL=C sort > cpp10.sorted
cmp python10.sorted cpp10.sorted
wc -l python10.sorted
sha256sum python10.sorted
```

With LF line endings the two sorted files contain 2,114,567 records each and agree byte for byte. Their SHA-256 is `3caeb7c0bdddea9c1b0e55d2425e3a42cf1ca95d93c210453384ece841b5d2ed`.
