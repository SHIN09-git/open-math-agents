# A vertex on eleven grids lies on a line contained in six grids

[中文](eleven.zh.md) · [Vertex bound of eleven](README.md) · [Python](eleven.py) · [C++20](dense.cpp) · [Endpoint checks](endpoints.hpp)

In a putative $\operatorname{srg}(99,14,1,2)$ call a triangle a line and an induced $3\times3$ rook graph a grid. Write $e_p$ for the number of grids on vertex $p$ and $d_T$ for the number on line $T$. A line with $d_T=6$ is red.

**Theorem.** If $e_p=11$, at least one of the seven lines through $p$ is red. Together with the [vertex bound of eleven](README.md), this gives

$$
\boxed{e_p\le 10+\mathbf1_{\{\text{a red line contains }p\}}.}
$$

We do not invoke an external exclusion of red lines. In particular, a vertex off the red lines belongs to at most ten grids, even if there are red lines elsewhere in the graph.

## 1. Reduction to 38 tables

Use the notation of the [vertex bound](README.md). Suppose $e_p=11$ and there is no red line through $p$. In the graph $D_p$ on the seven lines at $p$, two lines are adjacent if they share a grid. Each grid on $T$ supplies exactly one other line at $p$ in that grid, and the pair determines the grid. Thus the degree of $T$ in $D_p$ equals $d_T$. The complement $F$ has ten edges and no isolated vertex. Equation (2) of the vertex bound rules out degree one, and the [four-line theorem](../clique/README.md) rules out an independent four-set.

These filters leave 128,100 labelled graphs and 49 representatives under permutations of the seven labels. Use the row sums, inner products and adjacency tests of Sections 2–4 of the vertex bound, now on ten columns. Each group $X_e$ again has four corners, $R_e$ gives their four rows of vector entries, and $B_{eh}$ is the adjacency matrix from $X_e$ to $X_h$. This includes the internal blocks.

| Edges of $F$ | First | Second | Tables | Vertex | Block |
| --- | ---: | ---: | ---: | ---: | ---: |
| `02 03 14 15 24 26 35 36 46 56` | 81 | 18 | 88,030 | 2,678 | 24 |
| `03 05 14 15 25 26 34 36 46 56` | 14 | 12 | 3,848 | 674 | 14 |
| Other 47 representatives | 341 | 64 | 48,510 | 26 | 0 |
| Total | 436 | 94 | 140,388 | 3,378 | 38 |

“Vertex” is the preliminary Python test. C++ applies the block test directly to all 140,388 tables. We now need only the last 38. So far the four rows per group have names but no assignments of endpoints.

## 2. The equations at one endpoint

Fix a line $T_i$ at $p$. Choose one of its other vertices $a$ and write $b$ for the other endpoint. For each group $h$ containing label $i$, let the binary column $s_h$ indicate the two vertices in $X_h$ adjacent to $a$. There are six choices in each of six groups. All patch vectors $v_f$ vanish at the fourteen endpoints and at $p$. Reading $Av_f=-4v_f$ at $a$ gives

$$
\sum_{h\ni i}s_h^\top R_h=0. \tag{5}
$$

For any corner $x\in X_e$, count its common neighbours with $a$. The total is $2-[x\sim a]$. The vertex $p$ does not contribute. Among the fourteen endpoints, only $b$ can contribute. Since $[x\sim a]+[x\sim b]=[i\in e]$, exactly $2-[i\in e]$ common neighbours are corners. Thus

$$
\sum_{h\ni i} B_{eh}s_h=(2-[i\in e])\mathbf1_4
\qquad\text{for every one of the 21 groups }e. \tag{6}
$$

Equation (6) uses the same matrix for all four rows of each summand. For a line, retain the six-tuples satisfying (5) for which every $e$ admits matrices satisfying (6). At this stage different $e$ can use separate completions. Reject a table if even one line has no such six-tuple. This eliminates 14 tables from the second row and 22 from the first.

## 3. Consistency between two lines

At $e=ij$ the chosen endpoints on lines $i$ and $j$ have exactly one common neighbour in $X_e$. Their chosen two-element sets must intersect in one vertex. Equivalently, the two partitions into pairs must differ. Remove a choice on one line if the other line has no compatible choice. Repeat until stable.

Python orients each line by making the chosen endpoint see corner zero of its first incident group. Interchanging the endpoints on that line complements all six choices at once. C++ retains both orientations. For the two tables, the numbers of remaining choices in label order 0 through 6 are as follows.

| Table | Python | C++ |
| --- | --- | --- |
| One | `864 864 36 144 36 144 108` | `1728 1728 72 288 72 288 216` |
| Two | `864 864 144 36 144 36 108` | `1728 1728 288 72 288 72 216` |

Process lines in increasing order of the number of remaining choices, breaking ties by label. For each $e$ retain only those matrices in each relevant block that can participate in at least one solution of (6). Take the union over the surviving six-tuples of this line. Deleting a matrix also deletes its reversed transpose choice. Now recheck equation (4) of the vertex bound,

$$
\sum_h B_{eh}R_h=-4R_e.
$$

Neither table passes these row equations. The endpoints and blocks of an actual graph would satisfy all equations simultaneously and could never be removed. This exhausts the cases. $\square$

## 4. Reproduction

First verify the structural input in [Section 5 of the four-line theorem](../clique/README.md). For the case $e_p=11$ use either route below in this directory. For the displayed bound on all vertices, also exclude $e_p\ge12$ as in [Section 6 of the vertex bound](README.md).

```sh
python3 -B eleven.py
g++ -O3 -std=c++20 -Wall -Wextra -pedantic dense.cpp -o dense
./dense --eleven
```

Python expands the surviving product classes into matrices and uses prefix sums to find the supported contributions. C++ retains actual matrices throughout and directly enumerates possible summands of (6). Both use only standard libraries. For an optional table-by-table comparison, add `--tables`. The `T ` records give all tables and `B ` records the subset reaching the endpoint check. The encoding is that of the [previous check](README.md), now with ten columns per row.

```sh
python3 -B eleven.py --tables > python11.log
./dense --eleven --tables > cpp11.log
grep -E '^(T |B )' python11.log | LC_ALL=C sort > python11.sorted
grep -E '^(T |B )' cpp11.log | LC_ALL=C sort > cpp11.sorted
cmp python11.sorted cpp11.sorted
wc -l python11.sorted
sha256sum python11.sorted
```

With LF line endings, the sorted files agree byte for byte on 140,426 lines, with SHA-256 `fe1ead6b112e44582282f202b4746c86336ecb3af3f4f048ca3eae9672fd98f5`.

## 5. Relation to the red-line exclusion

[Wu and Peng's preprint](https://doi.org/10.5281/zenodo.24834119) and their [companion repository v1.1.0](https://github.com/zxcipo753/conway99-symmetry-free-exclusions/tree/v1.1.0) give $d_T\ne6$. With that additional result, $e_p\le10$ holds at every vertex. The large six-prism enumeration in that work has not been rerun here.
