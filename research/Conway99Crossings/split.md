# Counting split mate pairs gives a lower bound of 36 lines

[中文](split.zh.md) · [Covering theorem](density/cover.md) · [Transverse partners](partners.md) · [Hand calculation for 34](spread.md) · [Python](split.py) · [C++20](split.cpp)

In an $\operatorname{srg}(99,14,1,2)$ call triangles lines and induced $3\times3$ rook graphs grids. Write $d_I$ for the number of grids on $I$ and $q(I)$ for the number of triangular prisms with face $I$. Put

$$
\mathcal L=\{I:d_I\le2,\ q(I)\le10\}.
$$

**Theorem.** $|\mathcal L|\ge36$. These lines cover all 99 vertices with at least nine incidences beyond one per vertex.

The [covering theorem](density/cover.md) gives at least one such line at every vertex. To go beyond the immediate bound of 33 we need to allow several such lines at the same vertex. Here we count both the preserved and the split mate pairs of a matching. Two implementations check the resulting integer inequalities on lines and at vertices. We need neither the external exclusion of six-grid lines nor the intermediate bound of 34.

## 1. Two classes of lines and a crossing

The [basic counts](README.md) give $d_I\in\{0,1,2,3,4,6\}$, $q(I)\ge2d_I$, and $q(I)\ne11$ since it counts fixed points of a permutation on twelve objects. Call a line transverse if $q(I)=12$. Two disjoint lines with three edges between them are partners. Put

$$
\mathcal T=\{I:d_I\le2,\ q(I)=12\}.
$$

Suppose $|\mathcal L|\le35$. Let $b_p$ count members of $\mathcal L$ through $p$. By the covering theorem,

$$
b_p\ge1,\qquad \sum_p(b_p-1)=3|\mathcal L|-99\le6. \tag{1}
$$

Under this assumption **all transverse lines are pairwise disjoint**. By the intersecting-transversals argument of [Wu and Peng](https://doi.org/10.5281/zenodo.24834119), intersecting transverse lines lie in a grid whose four vertices off both lines each have $b_p\ge4$. See the [derivation for an intersection](spread.md). These four vertices alone force a surplus of twelve, contradicting (1). In fact this case has at least 37 lines.

Write $t_p$ for the indicator of a member of $\mathcal T$ through $p$. In the point graph $D_p$ on the seven lines through $p$, two are adjacent if they span a grid. The degrees are the $d_I$. Write $m_p$ for the number of disjoint edge pairs. Define

$$
w_I=\begin{cases}
0&I\in\mathcal T,\\
\min(d_I,2)&I\notin\mathcal T,
\end{cases}
\qquad
a_I=12-q(I),\quad u_I=12-2d_I,\quad s_I=u_I-a_I,
\qquad
V_p=\sum_{I\ni p} w_I u_I-4m_p .
$$

Call two disjoint lines with exactly two edges between them a pairing. Line $I$ belongs to $3a_I$ pairings. The [crossing count](README.md) selects two pairings whenever two grids meet in $p$ alone, giving $4\sum_p m_p$ line occurrences. A pairing $\{I,K\}$ is selected at most $\min(w_I,w_K)$ times, since a repeat changes the grid on both sides and transverse lines have no such pairings. Thus $2\min(x,y)=x+y-|x-y|$ gives

$$
4\sum_p m_p\le3\sum_I w_I a_I-\sum_{\{I,K\}\text{ pairing}}|w_I-w_K| .
$$

Distributing each line over its three vertices gives

$$
\sum_p V_p\ \ge\
\sum_p\sum_{I\ni p} w_I s_I+\sum_{\{I,K\}\text{ pairing}}|w_I-w_K| . \tag{2}
$$

## 2. Counting both terms in one matrix

Fix a line $J$. Each of its three vertices gives a branch of twelve external neighbours. Each branch contains six mate pairs, the two endpoints of each of the other lines through its base vertex. Between branches are perfect matchings. Remove the mate pair in each branch for every grid on $J$. This leaves $k=6-d_J$ positions per branch, representing the non-neighbours of $J$ in the point graph. The matchings remain perfect.

For two branches form a $k\times k$ matrix with $x_{IK}$ the number of matching edges between their positions $I,K$. The row and column sums are two. For branch bases $p,r$, the lines $I,K$ through $p,r$ are distinct from $J$ and disjoint from each other. Besides $pr$ the links between them are exactly the $x_{IK}$ matching edges.

* **Entry two.** The mate pair is preserved and $I,K$ are partners. Join the corresponding positions to form a tripartite graph $P_J$. By [mate pair transport](spread.md), for $p\in I$ the sum of the degrees of position $I$ over all $P_J$ with $J\ni p$ is $s_I$. There is no triangle in $P_J$ since the three mate pairs would give another grid or a $K_{3,3}$.
* **Entry one.** The mate pair splits and $I,K$ form a pairing. Each pairing occurs in at most two matrices since each of its two links determines a unique $J$.

Mark any position representing a member of $\mathcal T$ with T. It must meet a two in each of the other two parts by transversality. If $J\in\mathcal T$ there are no T positions or entries two. The latter follows from the bound of two square edges off a grid, as in [Section 3 of the proof of 34](spread.md).

Across the three matrices for $J$, assign $6(w_I+w_K)$ for each two and $3|w_I-w_K|$ for each one. Write $C_J$ for the total. Then (2) gives

$$
\sum_J C_J\le6\sum_p V_p . \tag{3}
$$

## 3. Two bonuses

**Two T positions.** Let $f_J$ count edges with both ends marked T in $P_J$. With at most one T per part and no triangles, $f_J\le2$. Set

$$
A(0)=0,\qquad A(1)=18,\qquad A(2)=24 .
$$

On $\mathcal T$ put an edge in a graph $H$ between any partners that do not share a grid. Let $h=|\mathcal T|$, $e=|E(H)|$. Each edge contributes once in each of three $P_J$ since its three links each determine a line $J$. If one such $J$ shared a grid with one side, there would already be a parallel partner in the grid through the other end of the link. Uniqueness of the partner through that point puts both sides in the grid. Conversely, the positions for partners parallel in a grid have already been removed. Thus $\sum_J f_J=3e$.

The [transverse partner theorem](partners.md) gives $\Delta(H)\le2$, so $e\le h$. At a degree-two vertex $T$ of $H$ its two neighbours $F,K$ are transverse partners of $T$ and have one or three links to one another. Three would give a grid with $T$, so there is just one, a mate edge in a branch at $T$. Its endpoints and the branch base form a line $J$. In $P_J$ there are two T-to-T edges with central position $T$. Distinct degree-two vertices give distinct such $J$, since the centre is unique. Therefore

$$
\#\{J:f_J=2\}\ge2e-h,\qquad
\sum_J A(f_J)=54e-12\#\{J:f_J=2\}
\le30e+12h\le42h=14\sum_p t_p . \tag{4}
$$

**Degree sequence $0333333$.** Write $\eta_p=[D_p\text{ has degree sequence }0333333]$. At such a vertex the isolated label must belong to $\mathcal L$. Mark it N. Add four per edge between an N and a T position in $P_J$, writing $r_J$ for the number of these edges. For fixed $p$, at most four edges across the $P_J$ involve this N. They give transverse partners of the isolated line, each counted at most once since it has only one link at $p$, and [every line has at most four transverse partners](partners.md). We obtain

$$
W_J=C_J+A(f_J)+4r_J,\qquad
\sum_J W_J\le\sum_p(6V_p+14t_p+16\eta_p). \tag{5}
$$

## 4. An integer table for each part

At $p\in J$ list the positions in the part as a word. Keep the T and N labels and write the weights $0,1,2$ elsewhere. Sort with digits first. Assign a value $P(J,p)$ to this word.

* For $d_J=6$ assign zero. For $d_J=3,4$ use the table below, with zero for unlisted words.

| $d_J$ | Word and value |
|---|---|
| 3 | $011\mapsto-4,\ 01T\mapsto12,\ 02T\mapsto24,\ 111\mapsto-1,\ 11T\mapsto14$ |
| 3 | $122\mapsto3,\ 12T\mapsto24,\ 22N\mapsto4,\ 22T\mapsto12$ |
| 4 | $01\mapsto6,\ 02\mapsto12,\ 12\mapsto6,\ 1T\mapsto12,\ 2T\mapsto24$ |

* For $d_J\le2$ let $z,a$ count digits 0 and 1 respectively. If $J\in\mathcal T$ assign $6([z=1]+[z+a=1])$.
* If $J\in\mathcal L$ use the following table, again with zero for unlisted cases.

| Condition on the word | $d_J=1$ | $d_J=0,2$ |
|---|---:|---:|
| With T, $z=a=0$ | 16 | 12 |
| With T, $z=0,\ a>0$ | 8 | 8 |
| Without T, $z=1,\ a=0$ | $-14$ | $-6$ |
| Without T, $z=1,\ a>0$ | $-4$ | $-4$ |
| Without T, $z=0,\ a=1$ | $-2$ | 0 |

**Line inequality.** For each line,

$$
\sum_{p\in J}P(J,p)\le W_J. \tag{6}
$$

**Vertex inequality.** For each vertex,

$$
\sum_{J\ni p}P(J,p)\ge6V_p+14t_p+16\eta_p+8-130(b_p-1). \tag{7}
$$

The next section verifies both inequalities. Summing (6) and (7) against (5) cancels the same terms $P(J,p)$ and gives

$$
130\sum_p(b_p-1)\ge8\cdot99=792 .
$$

This exceeds $130\cdot6=780$ from (1) by twelve. Hence $|\mathcal L|\ge36$.

## 5. Verification of the two inequalities

### Lines

There is at most one T per part. N only occurs beside a degree-three line, in word $22N$. Sort the positions in each part and consider multisets of three words. The minimum is unchanged by relabelling positions in a part or permuting the three parts.

* **Degrees three and four.** Python enumerates nonnegative integer matrices with row and column sums two. C++ chooses the partial matching of twos. The remaining rows and columns have two ones each. Two remaining rows give the all-ones matrix and three give the all-ones matrix minus a permutation matrix. For fixed twos, keep only the least cost for the ones, since only twos enter the constraints across matrices. Each T must be matched by a two on each side. Check that the twos in the three matrices do not close a triangle. Minimize $W_J$ directly.
* **$J\in\mathcal L$.** In each pair of parts fix the entries two incident to T positions and count their cost. Exclude triangles on three T positions. Sort the remaining row and column weights as $x_i,y_i$. The remaining cost is at least $6\sum_i|x_i-y_i|$. Indeed a two contributes $6(x+y)\ge6|x-y|$ and can be relaxed to two units paying $3|x-y|$ each. There are two units per row and per column, and pairing in sorted order minimizes total absolute difference. C++ computes the same bound from differences in counts at thresholds 0 and 1.
* **$J\in\mathcal T$.** All entries are at most one. Cut the weights at each threshold $i=0,1$. For $a,b$ positions of weight at most $i$ in the two parts, at least $2|a-b|$ units cross the cut. If $a=b=1$, at most one unit lies between the two low positions, so at least two cross. Thus each threshold contributes at least $6\max(|a-b|,[a=b=1])$. The two cuts together count absolute differences.

| Type of $J$ | $d_J$ | Word triples | Lower estimate equals table sum |
|---|---:|---:|---:|
| High | 3 | 969 | 52 |
| High | 4 | 165 | 25 |
| $\mathcal L$ | 0 | 20,825 | 80 |
| $\mathcal L$ | 1 | 8,436 | 57 |
| $\mathcal L$ | 2 | 2,925 | 38 |
| $\mathcal T$ | 0 | 4,060 | 28 |
| $\mathcal T$ | 1 | 1,771 | 21 |
| $\mathcal T$ | 2 | 680 | 15 |

These 39,831 cases include triples that may be unrealizable. Equality in the last column is for the estimate used in the check. Degree six has all terms zero.

### Vertices

Enumerate seven-vertex graphs with at most one T mark. Exclude degree five and, by the [four-line theorem](clique/README.md), any four-clique. A line on six grids is transverse, so there is at most one degree-six vertex or T mark in total. T must have degree at most two. The remaining vertices of degree at most two correspond to $\mathcal L$ and there must be at least one. For degree sequence $0333333$ mark the isolated vertex N. For each vertex form its word from all its non-neighbours among the other six. Compute (7) using

$$
m_p=\binom{|E(D_p)|}{2}-\sum_{J\ni p}\binom{d_J}{2}.
$$

Python generates 37,645 graph and mark combinations with nondecreasing degrees. If degree $i$ has multiplicity $m_i$, count the case with weight $7!/\prod_i m_i!$, since all orders among vertices of equal degree have already been included. C++ checks all $2^{21}$ edge masks. Both obtain 4,032,284 labelled graph and mark combinations.

| $b_p$ | Cases | Minimum left minus right in (7) |
|---|---:|---:|
| 1 | 515,074 | 0 |
| 2 | 887,040 | 0 |
| 3 | 1,052,100 | 44 |
| 4 | 876,855 | 80 |
| 5 | 511,665 | 180 |
| 6 | 173,754 | 282 |
| 7 | 15,796 | 368 |

### Reproduction

Run in this directory. Both programs use only their standard libraries.

```sh
python -B split.py > py.txt
c++ -O2 -std=c++20 split.cpp -o split
./split > cpp.txt
cmp py.txt cpp.txt
```

Each output has 803 lines. Each group header gives its name, size, minimum gap, multiplicity of that gap and sum of gaps. Subsequent lines give gaps and frequencies. The SHA-256 with LF endings is `f226cf1f418e412d5989f3e33ced3201b4790b396a76c1c8047d67caf7b2b13e`. The programs verify (6) and (7). The graph arguments, covering theorem and four-line theorem are given here and in the linked proofs.
