# At most 97 grids in a putative Conway graph

[中文](gap.zh.md) · [Global bound of 96](linebudget.md) · [Square matchings and the bound 98](squares.md) · [Code](gap/) · [Scores for ten local graphs](gap/scores.txt)

**Theorem.** If an $\operatorname{srg}(99,14,1,2)$ exists, its number $g$ of induced $3\times3$ rook graphs satisfies

$$
\boxed{g\le97.}
$$

Call triangles lines and rook graphs grids. Let $e_p,d_T$ count the grids through a point $p$ and on a line $T$ respectively. A red line, with $d_T=6$, gives [the bound 86](../red_cube.md). Assume henceforth that there are no red lines.

We use the local assertion and crossing count of [Square matchings](squares.md). Each point gets a score with nonnegative total. A point in nine grids scores at most $-7$, one in eight grids at most 69. With 98 grids there would be 90 points of the first kind and nine of the second, for a total at most $-630+621=-9$.

## 1. One grid short

By the [vertex bound of nine](nine.md), $f_p=9-e_p$ is a nonnegative integer. Put $t=99-g$ and write $A$ for the adjacency matrix. Every vertex has four neighbours in any grid containing it and one in any other grid. Hence

$$
\sum_p f_p=9t,\qquad Af=3f+t\mathbf1. \tag{1}
$$

When $t=0$, every point lies in nine grids. When $t=1$, a point with $f_p\ge2$ would force $3f_q+1\ge2$ for every neighbour $q$. Fourteen positive values would exceed the total of nine. Thus $f_p=1$ at nine points and vanishes elsewhere.

In fact the nine points form a grid. By (1) they have four neighbours each in the set, and an outside point sees just one of them. All common neighbours of two points in the set are therefore inside it. The four neighbours in the set of any one point form two mate pairs. The four corners of the corresponding intersecting lines are also in the set and each needs two neighbours among the corners. By the [restriction on internal edges](README.md), these form the square. Only the number of points will be needed.

## 2. Marking lines and scoring bridges

At $p$ label the seven lines $T_0,\ldots,T_6$ and put $d_i=d_{T_i}$. The local graph $D_p$ joins lines sharing a grid and has $e_p$ edges. If any line at $p$ has degree zero, mark one such line and put $M_p=1$. Otherwise put $M_p=0$. Write $o_j$ for the indicator that $T_j$ is marked at $p$. A mark is local to its point. For $e_p=9$ the [square matching theorem](squares.md) gives exactly one degree-zero line.

Use [the crossing and bridge argument](squares.md), Section 4. Write

$$
m_p=\binom{e_p}2-\sum_i\binom{d_i}2.
$$

Each crossing selects one direction, giving two pairs of lines with exactly two connecting edges each. Let $c(T,U)$ count selections of a pair. Fix a directed edge $py$ on a base line $I=T_i$. After deleting the pairs used by grids on $I$, the labels of remaining mate pairs at $p$ form

$$
J_i=\{j\ne i: ij\notin E(D_p)\}.
$$

Pull the mate pairs at $y$ back to the fibre at $p$ by the matching. This pairs up two copies of each label in $J_i$. For one pair $j,k$ let $U$ be the corresponding line at $y$. The indicator $o_U$ refers to its mark there. For $j\ne k$ put

$$
h=c(T_j,U)+c(T_k,U),\qquad
r_j=\min(2,d_j-[jk\in E(D_p)]),
$$

and similarly for $r_k$. By the bridge argument, $c(T_j,U)\le\min(r_j,d_U)$ and likewise for $k$. For $j=k$ the pair is intact and we set $h=0$. The sum of $h$ over all pairings on all directed edges equals $8\sum_p m_p$.

**First correction.** Depending only on the degree of the base, set

$$
(\beta_0,\beta_1,\beta_2,\beta_3,\beta_4)=(0,1,1/4,1,0),\qquad u=\beta_{d_i}.
$$

For a line at the relevant point write $P(T)=(2+u)o_T+[d_T=1]$. On split pairs add $P(U)-(P(T_j)+P(T_k))/2$ to $h$. On intact pairs add $2u(o_U-o_j)$. Both corrections cancel in the global sum. Reversal keeps the base and the split or intact status. A split pair gives a full term in one direction and loses half at each of its two endpoints in the reverse direction.

**Second correction.** Subtract $u\,o_U(o_j+o_k)$ on each pair. For the undirected edge $py$ write $x_{py}$ for the number of matching edges whose endpoints both belong to marked pairs. The subtraction over both directions is $2u x_{py}$. If $u>0$ the base has positive degree and the marked pairs are among those remaining. Then

$$
2\sum_{\{p,y\}\subset I}x_{py}\le \frac83\sum_{p\in I}M_p. \tag{2}
$$

If fewer than three points have marks, at most one fibre pair contributes and $x_{py}\le2$. With three marks we need only rule out two values of two and a third positive value. If both values out of $p$ equal two, the four corners of the marked line at $p$ and $I$ already have two sides preserving the endpoint on $I$. A positive third value gives another side or a diagonal. Four corners for a non-grid pair have at most two internal edges, a contradiction.

Thus adding $8uM_p/3$ for each point on the base covers the subtraction. No use of (2) is needed for $u=0$.

**Upper bound per pair.** After the two corrections but before the addition just described, a pair contributes at most

$$
\begin{aligned}
w_i(j,j)&=2u(1-2o_j),\\
w_i(j,k)&=\max\{2+u(1-z),\ 1+\min(1,r_j)+\min(1,r_k),\ r_j+r_k\}\\
&\quad -(1+u/2)z-\tfrac12([d_j=1]+[d_k=1])\qquad(j\ne k),
\end{aligned}\tag{3}
$$

where $z=o_j+o_k$. For an intact pair maximize over the two values of $o_U$. For a split pair the three terms in the maximum correspond to a marked $U$, $d_U=1$, and $d_U\ge2$. An unmarked degree-zero line gives zero before subtracting the source terms and is covered too.

## 3. Joint check at the three points of a line

Arrange the four corners $X_{ij}$ by endpoint bits. For $j\in J_i$, let $s_{ij}$ count the matchings on base $T_i$ preserving the pair with label $j$, out of the two at $p$. This counts the edges in $X_{ij}$ preserving the endpoint on $T_i$. Let $\delta_{ij}$ count diagonals and $L_{ij}$ all internal edges. By the [restriction on internal edges](README.md),

$$
L_{ij}=s_{ij}+s_{ji}+\delta_{ij}\le2,\qquad
(s_{ij}+s_{ji})\delta_{ij}=0. \tag{4}
$$

Summing over $j\in J_i$ put

$$
a_i=\sum_j s_{ji},\qquad b_i=\sum_j s_{ij},\qquad H_i=\sum_j\delta_{ij}.
$$

Give each incident point and line the following additional term.

| $d_i$ | Condition | $\ell_i$ |
| ---: | --- | ---: |
| 3 | $(a_i,b_i,H_i)=(0,2,2)$ | $-1/3$ |
| 3 | Otherwise | $1/6$ |
| 4 | $H_i=4$ | $-2$ |
| 4 | $H_i=0$ | $1$ |
| Any | All remaining cases | 0 |

**The three terms on any one line have nonnegative sum.** For a short exhaustive proof call the fibres $A,B,C$. Remove the pairs on grids through the base. Each fibre retains $2r$ vertices with $r=6-d_i$. Label $A$ in consecutive mate pairs, and transport its numbering to $B,C$ along the two matchings from $A$. These become the identity. It remains to choose the mate involutions on $B,C$ and the permutation $\pi$ from $B$ to $C$.

For a mate pair $x,y$ in any fibre the number of outward matchings taking it to a mate pair is $s_{ij}$. A round trip in the cyclic order $A,B,C,A$ acts by $\pi$ in all three fibres. Of $x,y$, the number of fixed points of $\pi$ is $s_{ji}$ and the number sent to their mates is $\delta_{ij}$. Indeed the four images in the other fibres are $X_{ij}$. An edge between these fibres preserves the $j$ endpoint if its two preimages agree and is diagonal if they are mates. Apply (4) in all three fibres.

| Base degree | Trials | Meeting (4) | One negative term | Two or more |
| ---: | ---: | ---: | ---: | ---: |
| 4 | $3^2\cdot4!=216$ | 104 | 12 | 0 |
| 3 | $15^2\cdot6!=162000$ | 89,488 | 1,152 | 0 |

[The check](gap/check.py) also verifies that whenever one term on a degree-four line is negative both others have $H_i=0$. This proves the claim in both rows.

Write $P_{iy}$ for the multiset of pairs read from $p$ towards $y$ on $T_i$. Define

$$
S_p=-8m_p+\sum_i\left(
\frac83\beta_{d_i}M_p+\ell_i+
\sum_{y\in T_i\setminus\{p\}}\sum_{jk\in P_{iy}} w_i(j,k)
\right).
$$

Equation (3) takes upper bounds, while (2) and this section add terms with nonnegative total. Hence

$$
\boxed{\sum_p S_p\ge0.} \tag{5}
$$

## 4. A point in eight grids

For each base take twice the maximum in (3) summed over one arbitrary pairing. Take the largest $\ell_i$ allowed at each degree. [The census and check](gap/check.py) give the following counts.

Seven-vertex graphs with eight edges, maximum degree at most four and no four-clique give 180,390 labelled graphs in 77 orbits. One orbit violates Section 3 of [Double hits](../double_hits.md). Of the other 76, there are 75 with $24S_p\le1656$. Any two isolates can be exchanged, so the choice of mark among isolates is immaterial.

The remaining orbit has the preliminary bound $24S_p\le1944$. Its [ordered edges](gap/eight.txt) are `56 23 01 46 34 05 26 16`. Apply Sections 1–3 of [the square search](squares.md) to just eight squares, leaving $4(21-8)=52$ corners. This does not require any omitted group to be a non-grid. At the eighth square the [five counts](gap/eight-counts.txt) in the same order are

$$
180618,\quad5501,\quad332,\quad0,\quad0.
$$

Iteration of the common-neighbour test already eliminates the last 332 branches. Thus

$$
e_p=8\quad\Longrightarrow\quad S_p\le1656/24=69. \tag{6}
$$

## 5. A point in nine grids

Here we must require the seven bases to use the same corner edge counts. By the [local square matching theorem](squares.md) we have ten graphs, each with a unique isolate. Let $F$ be the twelve nonedges of $D_p$ and let $E(X,Y)$ count edges between two disjoint sets. Define a symmetric matrix for $e,f\in F$ by

$$
\Gamma_{ef}=
\begin{cases}
8-2L_{ij}&e=f=ij,\\
-E(X_e,X_f)&|e\cap f|=1,\ e\ne f,\\
4-E(X_e,X_f)&e\cap f=\varnothing.
\end{cases}
$$

Diagonal entries belong to $\{4,6,8\}$. Entries sharing one label lie in $[-8,0]$, the others in $[-12,4]$. Every row satisfies seven equations

$$
\sum_{f\in F:\ i\in f}\Gamma_{ef}=0\qquad(0\le i\le6). \tag{7}
$$

To see this, for $x\in X_e$ and $i\in e$, there are two neighbours of $x$ among all six groups containing label $i$. Counting common neighbours with the two endpoints on $T_i$ gives $1+2$, one of which is the endpoint seen by $x$. For $i\notin e$ the same count gives four corners, two for each endpoint. This proves the bound of eight on edges between groups sharing a label. Temporarily include all 21 groups. For $i\in e$ the constant term is eight and we subtract two per corner. For $i\notin e$ it is sixteen and we subtract four per corner. Columns for grids vanish by the unique neighbour property outside a grid, so deleting them preserves (7).

For fixed $\Gamma$ and base $i$ combine the two pairings into a multigraph on $J_i$, allowing loops. Each label has degree four with a loop counting twice. The number of loops at $j$ is $s_{ij}\le L_{ij}$. The multiplicity between distinct labels $j,k$ is at most $-\Gamma_{ij,ik}$, since each pair uses a different edge from $X_{ij}$ to $X_{ik}$.

Enumerate these multigraphs at each base, retaining the maximum total of (3) for each vector of loop counts. Across bases (4) requires $s_{ij}+s_{ji}$ to be either zero or $L_{ij}$. Then $\delta_{ij}=L_{ij}-s_{ij}-s_{ji}$ determines the remaining flag term. Since only the loop counts affect the other conditions, taking the maximum preserves an upper bound.

| Edges | Symmetric matrices satisfying the ranges and (7) | Maximum relaxed $24S_p$ |
| --- | ---: | ---: |
| `010203041213142535` | 2,734 | -168 |
| `010203041213152425` | 19,807 | -168 |
| `010203041213152434` | 5,112 | -392 |
| `010203041213152435` | 24,254 | -384 |
| `010203041213152445` | 6,796 | -174 |
| `010203041213243545` | 15,693 | -192 |
| `010203041213253545` | 1,234 | -300 |
| `010203041215253435` | 11,109 | -468 |
| `010203121425343545` | 20,013 | -168 |
| `010203141524253435` | 15,607 | -456 |

[The table](gap/scores.txt) covers 122,359 matrices. The last column reports relaxed maxima, with no claim of realizability. This gives

$$
e_p=9\quad\Longrightarrow\quad S_p\le-168/24=-7. \tag{8}
$$

For $g=99$, (8) alone contradicts (5). For $g=98$, (1), (6) and (8) give $\sum_p S_p\le90(-7)+9\cdot69=-9$, again contradicting (5). Thus $g\le97$. $\square$

## 6. Two ways to check the matrix calculation

Work in [`density/gap`](gap/). Python 3.10 or later and C++20 require only standard libraries. All scores are scaled by 24.

* [C++](gap/gap.cpp) lists twelve integers per row, closing each label sum at its last occurrence. Assign an outstanding row with fewest candidates, restricting the others by symmetry. For each matrix generate degree-four multigraphs directly. Combining the seven bases, include the largest flag term at each base provisionally. Skip a branch if the running score plus all remaining maxima cannot improve the record.
* [Python](gap/verify.py) removes isolated label 6 first. The other six columns sum to zero, since adding the six other label equations and subtracting that for 6 gives twice this sum. The equations recover all incident columns. Use bit sets to align symmetric entries. Generate the two pairings separately and then combine them. The initial record is the saved score minus one. This requires attaining the saved value, excluding all larger values and matching the matrix count.

First see Section 7 of [the square matching proof](squares.md) and its references for the local assertion. The new checks in Bash are

```bash
set -e
python3 -B check.py
python3 -B check.py --list > graphs.txt
g++ -std=c++20 -O3 -Wall -Wextra -pedantic gap.cpp -o gap
./gap < graphs.txt > cpp.txt
diff -u scores.txt cpp.txt
python3 -B verify.py > python.txt
diff -u scores.txt python.txt
g++ -std=c++20 -O3 -march=native ../squares/search.cpp -o squares
./squares --audit < eight.txt > replay.txt
diff -u eight-counts.txt replay.txt
```

`check.py` performs the three-fibre and eight-grid score checks and reads two saved transcripts. The subsequent commands recompute those transcripts. `verify.py` accepts optional zero-based row numbers for a subset.
