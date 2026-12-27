# Twelve corners and six partitions

**Theorem.** Let $T_0,T_1,T_2$ be three pairwise nonadjacent vertices of $D_p$, each with $a=2$. Among the four remaining lines through $p$, at most **four** of the six pairs lie in grids together.

The proof uses [the nineteen-point configuration](triple.md#1-the-forced-edges) and a small finite enumeration. It needs neither the charge estimates nor the numerical tables. [中文证明](resolution.zh.md)

## 1. Twenty-four triples on twelve points

Let $H$ be the nineteen-point set from the three lines. It consists of $p$, six other line points and the twelve corners $X$ from the pairs among $T_0,T_1,T_2$. The weights on the three sets are $3,2,1$. Each point outside $H$ sees total weight three. The 80 outside points fall into three classes.

| Points | Number | Neighbors in $H$ |
| --- | ---: | --- |
| The other neighbors of $p$ | 8 | $p$ alone |
| Corners with one label among $T_0,T_1,T_2$ | 48 | One line point and one member of $X$ |
| Corners with neither label among the three | 24 | Three members of $X$ |

Indeed each nonneighbor of $p$ has exactly two neighbors adjacent to $p$, and these determine its labels. Call the last class $Z$. Each $z\in Z$ determines a block $B_z=N(z)\cap X$ of size three. Only points of $Z$ can supply exterior common neighbors to a pair in $X$.

Let $N_H(x)$ denote neighbors in $H$. For $x,y\in X$, $x\ne y$, the number of blocks containing both, with multiplicity, must be

$$
q(x,y)=2-[x\sim y]-|N_H(x)\cap N_H(y)|. \tag{32}
$$

The sum over $y\in X$ different from $x$ is twelve. One can count directly. Each corner sees two line points and two corners. Each line point sees four corners and each corner sees two, so the common-neighbor subtraction sums to $2\cdot3+2\cdot1=8$. The other two terms give $22-2$. It follows that each $x$ belongs to six blocks, since each of its blocks contributes twice.

## 2. What a grid forces

Group $Z$ into six sets of four by its two labels among the remaining four lines through $p$. If those two labels form a grid, each $x\in X$ has exactly one neighbor there. Indeed $x$ is outside that grid and sees neither $p$ nor the initial line points of the grid. Thus the four blocks form a partition of $X$.

If five of the six label pairs are grids, they already use five appearances of each $x$. The remaining four blocks must **also** form a partition, even if their labels do not form a grid. Hence five or more grid pairs require six partitions satisfying (32).

A block $B$ is possible only if all its pairs have positive quota and

$$
|N_H(v)\cap B|\le2-[v\in B]\qquad(v\in H). \tag{33}
$$

This uses the common-neighbor count for $v$ and the point $z$ supplying the block. If four blocks arise from a grid, the corresponding four points of $Z$ form a square. Whenever $x\notin B$ and the cell carrying $x$ is adjacent to the cell carrying $B$, the former cell supplies **one further** common neighbor of $x,z$. Hence

$$
|N_H(x)\cap B|\le1 \quad\text{in this case}. \tag{34}
$$

Call a partition admissible for a square if some choice of opposite cells satisfies (34) everywhere. There are three choices. We must have at least five admissible partitions in the six.

## 3. Enumerating the candidates

The graph on $H$ depends on just one parameter $k$. At each initial line, the two inactive endpoints relative to the other two lines may be the same or different. Let $k$ count how many of the three lines use different endpoints. We can permute the three lines and swap their two endpoints independently. Thus there are four cases.

For clarity, index lines cyclically and use endpoints $0,1$ on each. The endpoint inactive relative to the next line is zero, and the one inactive relative to the previous line is $[i<k]$ on line $i$. In a corner array include the two sides corresponding to active endpoints. Also include the two edges exchanging the inactive images at opposite ends of each line, as proved in [the triple lemma](triple.md). These are all the edges between corners.

Generate the blocks passing (33) and the positive-quota test. Partition by including the first unused point in the next block. Each partition uses twelve distinct unordered pairs. A resolution here means an unordered choice of six partitions meeting all the quotas (32). At each step choose a pair of remaining quota one. Exactly one of the partitions still needed must cover that pair. Try every such partition that does not exceed a quota, subtract its twelve contributions and recurse. Every generated partition contains a pair whose **initial** quota is one, checked directly. Therefore if all such pairs are exhausted there are no further partitions to use.

| $k$ | Partitions | Admissible for a square | Resolutions | Numbers of admissible partitions per resolution |
| ---: | ---: | ---: | ---: | --- |
| 0 | 2,185 | 1,269 | 10 | 2 in four, 3 in four, 4 in two |
| 1 | 2,551 | 1,369 | 0 | — |
| 2 | 2,902 | 1,525 | 2 | 3 in both |
| 3 | 1,672 | 1,129 | 0 | — |

No resolution has the required five admissible partitions. This proves the theorem. The table is an upper-bound computation. The twelve resolutions in it need not be realizable in a graph.

Run `python -B resolution.py` to check just this result. The [Python program](resolution.py) branches on the least frequent remaining single-quota pair. The [independent C++20 implementation](incidence/resolution.hpp), included in [`./audit --cycle`](incidence/audit.cpp), builds the arrays using unordered labels, orders the original single-quota pairs once and uses those as pivots. Both report the same counts.
