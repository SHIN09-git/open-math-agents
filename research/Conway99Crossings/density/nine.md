# A unique candidate complement for ten grids at one vertex

[中文](nine.zh.md) · [Counts](nine/counts.txt) · [Basic equations](README.md) · [Audit](nine/audit.py)

Let a line be a triangle, a grid an induced $3\times3$ rook graph, and a red line one lying in six grids. Suppose an $\operatorname{srg}(99,14,1,2)$ has a vertex $p$ on exactly ten grids and no red line. Up to relabelling, the pairs of lines through $p$ sharing no grid must be

```text
02 04 13 15 25 26 34 36 45 46 56
```

This is graph 58 in the enumeration. Here we exclude the other 74 representatives and leave this one undecided.

## 1. Integer tables

Write $T_0,\ldots,T_6$ for the seven lines on $p$. Call their fourteen vertices other than $p$ endpoints. Choose one endpoint on each of $T_i,T_j$. Their common neighbour other than $p$ is a corner. Each pair of labels $e=ij$ gives a group $X_e$ of four corners. The 21 groups partition the 84 non-neighbours of $p$. Each corner sees two endpoints and twelve corners.

Join two of the seven lines when they share a grid, giving the point graph $D_p$. It has ten edges, and the degree of $T$ is $d_T$. Its complement $F$ has eleven edges. The absence of a red line through $p$ excludes isolated vertices of $F$, the equations below exclude degree one and the [four-line theorem](../clique/README.md) excludes an independent four-set. There are 203,385 labelled choices. Order the labels by nondecreasing degree, then minimize the edge list lexicographically within the degree classes. This gives 75 representatives.

Let $A$ be the adjacency matrix of the 99-vertex graph, $J$ the all-ones matrix and $h_e$ the indicator of $T_i\cup T_j\cup X_e$. Set

$$
P=3I-A+J/9,\qquad v_e=Ph_e.
$$

Since $A^2+A=12I+2J$, we have $P^2=7P$ and $AP=-4P$. Each $v_e$ vanishes at $p$ and the endpoints. For $e\notin F$ the nine vertices form a grid and $v_e=0$. Let $R$ consist of the columns $v_f$ restricted to the corners, with zero columns outside $F$. Write $m_{xf}=|N(x)\cap X_f|$. For $x\in X_e$,

$$
R_x(f)=
\begin{cases}
2-m_{xf} & f=e,\\
1-|e\cap f|-m_{xf} & f\ne e.
\end{cases}
\qquad \sum_{f\ni i}R_x(f)=0. \tag{1}
$$

The last equation follows from $\sum_{j\ne i}h_{ij}=(A+4I)\mathbf1_{T_i}$. For $e\in F$, the sorted values of $R_x(e)$ in its own group must be $2222,1122,1111,0112$ by [Section 2 of the point bound](README.md). Thus each such column is nonzero, excluding degree one in $F$.

Take a sorted multiset of four permissible rows for each group, writing $R_e$ for the resulting four rows. From $P^2=7P$,

$$
\Gamma_{ef}=\sum_{x\in X_e}R_x(f)
=h_e^\top v_f=\frac{v_e^\top v_f}{7},\qquad
\Gamma=\Gamma^\top,\qquad
\sum_e R_e^\top R_e=7\Gamma. \tag{2}
$$

First enumerate symmetric first moments $\Gamma$ obtainable as group sums. For each, enumerate tables of 21 multisets satisfying the outer-product condition. Sorting only names the four corners. It leaves their endpoint assignments open.

## 2. Necessary conditions for adjacency

**Endpoints.** Each line $T_i$ splits each of the six groups $X_{ij}$ into two pairs according to which endpoint the corners see. By $Av_f=-4v_f$, the twelve corners seen by one endpoint have row sum zero. Equivalently, give one pair in each group a plus sign and the other a minus sign. The sum of the six differences must vanish, since $\sum_{j\ne i}\Gamma_{ij,f}=0$ by (1) and (2).

There are three unordered splits of each group into pairs. In type $0112$ the centre and isolated corner are opposite in the square, since a diagonal edge cannot coexist with a row or column edge. So the entries 0 and 2 cannot be paired. For each line retain the splits occurring in some zero sum. In $X_{ij}$ the two lines need different splits to realize all four endpoint combinations. We only test whether distinct choices are available.

**Corners.** The adjacency block $B_{eh}$ from $X_e$ to $X_h$ has row sums specified by (1), and column sums from the reverse direction. We have $B_{he}=B_{eh}^\top$ and symmetric diagonal blocks with zero diagonal. The eigenvector equations at the corners give

$$
\sum_h B_{eh}R_h=-4R_e. \tag{3}
$$

First allow each corner to choose its neighbours independently. When choosing $k$ corners in another group, exclude those with reverse demand zero and include all with reverse demand four. Within the same group exclude the vertex itself. Reject a table if the required neighbour sum is impossible. Then list all binary $4\times4$ matrices with the specified margins for each unordered group pair. For one corner take the set of contributions from each block. Pick one from each set to sum to its target. Delete any matrix whose contribution has no such completion, also deleting the transpose choice. Revisit affected rows.

**Common neighbours.** For distinct $x\in X_e,y\in X_h$ let $s(x,y)$ count their shared endpoints. Strong regularity gives

$$
\sum_f (B_{ef} B_{hf}^\top)_{xy}+(B_{eh})_{xy}=2-s(x,y). \tag{4}
$$

Fix $x$ and vary $y$ over one group. For disjoint $e,h$ the target is $(2,2,2,2)$. If they share one label, two of the corners see the same endpoint as $x$, giving a permutation of $(1,1,2,2)$. If $e=h$, omit $y=x$ and use any permutation of $(1,1,2)$.

For each $f$ take the dot products of row $x$ of $B_{ef}$ with all four rows of $B_{hf}$. For $f=e$ set position $x$ of the row to 1 first, adding exactly the direct edge in (4). For $e=h$ use the same matrix on both sides and set the omitted coordinate to zero. Allow different occurrences of one block in separate summands to make independent choices. This relaxes the test.

Add one vector per summand. Partial sums are nonnegative, so discard any with an entry exceeding two. Work back from the targets to retain row choices and matrices occurring in some solution. Alternate (3) and (4) to a contradiction or a fixed point. If needed, choose a block and force each remaining matrix in turn, repeating the reductions. One block with every choice refuted suffices. Any actual graph supplies a completion in every test and at least one surviving branch.

## 3. Exhaustive traversal

1. [First moments](layers.hpp). The C++ enumeration solves (1) column by column and imposes symmetry on the group sums. For fixed $F$, take the lexicographically least upper triangle of $\Gamma$ under $\operatorname{Aut}(F)$ and weight it by the orbit size. A [Python enumeration](nine/first.py) reconstructs all matrices from four free columns by rational elimination and checks every representative and weight. Only the seven local labels are permuted.
2. [Outer products](nine/moments.hpp). Use the 66 upper triangular entries on eleven columns and the sums of squares of the sums and differences of each column pair, giving 176 quantities. Reject a choice if the residual lies outside the sums of the other groups' minima and maxima in any coordinate. Process groups in increasing order of remaining domain size. Solve identical residual problems at one level only once, giving a directed acyclic graph with one table per source-to-terminal path.
3. [State keys](nine/data.hpp). For each $F$ the seven linear equations have a minor of order seven nonzero modulo three, hence nonzero over the rationals. Write a full row as $uC$ in terms of its free coordinates $u$. The selected outer products sum to $C^\top(\sum u^\top u)C$, so the ten upper triangular entries on the free columns determine the residual at a given level. Keys are compared in full. The terminal test uses all 176 entries. Path counts use unsigned 64-bit integers with overflow checks.
4. [Scalar bounds](nine/bounds.hpp). Move $4R_e$ to the left of (3). Take both signs of each coordinate and of each sum and difference of two coordinates, giving 242 directions. Maximize each contribution independently. A negative sum of maxima is impossible. Iterate this test with the outer-product intervals before building the path graph. For large graphs, 128 pilot paths suggest up to 64 such necessary inequalities. Compute the maximum possible suffix score backwards for each inequality. Discard a branch only when the prefix plus that maximum is negative. If the specified row is absent give its own group 128 credit, enough to cover at most $12\cdot8$ loss elsewhere. Sampling only chooses inequalities.
5. [Endpoints](nine/balance.hpp), [single corners](nine/sums.hpp) and [blocks](nine/adjacency.hpp). Check a line as soon as its six groups are known. For sums, split the terms in two and match complementary partial sums. Encode the four free columns in base 256 in an unsigned 32-bit word. A difference has each coefficient bounded in absolute value by $16\cdot4=64$, or $24\cdot4=96$ for endpoints. Equality modulo $256^4$ therefore forces each difference to vanish, starting with the lowest digit. Hash lookups still compare the actual values.
6. **Independent replay.** The enumerator outputs every block survivor as `B` before using [common neighbours](nine/common.hpp). It labels subsequent survivors `OPEN` after a preliminary test branching on at most twelve blocks. The [second C++ program](nine/finish.cpp) includes no enumerator headers. It reconstructs the matrices for each `B` table row by row from the margins, tests a base-48 integer linear projection of (3) by sorting and matching, and uses 81-bit sets for the sums in (4). It can try every nonsingleton block for branching. The projection need only be a necessary test. This replay includes tables with no `OPEN` label.

## 4. Four candidates for graph 58

In the [full census](nine/all75.txt), graph 58 produced 2,768,987 tables and 1,041 preliminary survivors. Running `finish --open` on these leaves [four tables](nine/four58.txt) of weight one after single-level branching. These are necessary conditions only. Replay with `./finish < four58.txt` or regenerate with `./nine --grams --blocks 58 > 58.log` followed by `./finish --open < 58.log`. Expect exit 1 in each case. The ledger records preliminary counts.

## 5. Reproducing the other 74 graphs

There are 64,715 first moments in 39,790 orbits and 782,104,433,840 weighted paths. All 377,785 unweighted block tables were refuted by the independent replay. Run from `density/nine` with Bash, C++20 and Python 3.10 or later. Allow several GB for raw logs.

```bash
g++ -std=c++20 -O3 -march=native nine.cpp -o nine
g++ -std=c++20 -O3 -march=native finish.cpp -o finish
./nine --grams --blocks {0..57} {59..74} > all.log || test "$?" -eq 1 || exit 2
python3 -B audit.py --subset --finish ./finish --jobs 4 --sample 1 all.log > ledger.txt &&
    diff -u counts.txt ledger.txt
```
