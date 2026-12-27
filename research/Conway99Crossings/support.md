# A support bound for alternating patches

The alternating cases used in [the local tests](cycle.md) follow from a single eigenvector estimate. The estimate also applies when the point excess is positive. [中文证明](support.zh.md)

For alternating cycles the [four-bit argument](alternation.md) removes the excess hypothesis entirely. The first estimate below also applies to eigenvectors unrelated to the patches.

## 1. At most five edges per sign

Let $A$ be the adjacency matrix of a putative $\operatorname{srg}(99,14,1,2)$. Suppose $Av=-4v$, $v$ takes values $0,1,-1$, and $\|v\|^2=28$. Both sign classes have size 14 since $v$ is orthogonal to the all-ones vector.

Write $b_x$ for the number of neighbors with the same sign as a nonzero entry $x$. That entry has $4+b_x$ neighbors of the other sign. Counting edges between the sign classes from each side shows that the numbers of edges within them are equal, say $f$ each. At a zero entry $z$, the two numbers of neighbors of each sign agree, say $c_z$ each.

The sum of $c_z$ over the 71 zero entries is $14\cdot14-2f-(56+2f)=140-4f$. Now count the common neighbors of unordered pairs of positive entries.

$$
\begin{aligned}
182-f
&=\sum_{x:v(x)>0}\binom{b_x}{2}
 +\sum_{x:v(x)<0}\binom{4+b_x}{2}
 +\sum_{z:v(z)=0}\binom{c_z}{2}\\
&\ge 84+8f+\sum_{x:v(x)\ne0}\binom{b_x}{2}+140-4f-71.
\end{aligned}
$$

Here $\binom c2\ge c-1$ holds even at zero. Consequently

$$
5f+\sum_{x:v(x)\ne0}\binom{b_x}{2}\le29,\qquad f\le5. \tag{35}
$$

## 2. A lower bound on the three remaining pairs

At $p$ take four distinct labels $a,b,c,d$ with oriented pairs satisfying

$$
v_{ab}=-v_{bc}=v_{cd}=-v_{da}=v .
$$

By [the support calculation](cycle.md#1-alternating-signs) this vector meets the conditions of §1. Write $Y$ for the twelve corners on the other three labels. Their entries all have absolute value one. Each point $x\in Y$ sees four corners of opposite sign and none of its own sign among the sixteen corners on the alternating cycle. These already give $-4v(x)$ in the adjacency equation. Therefore the numbers of its positive and negative neighbors **within $Y$** must agree.

The four cycle arrays already supply four edges of each sign. By (35) there is room for at most one more edge of each sign. Every nonisolated vertex of the graph induced by $Y$ needs a same-sign neighbor there. Thus at most four of its twelve vertices can be nonisolated.

Assign excess zero to a grid edge and use $\epsilon_{ij}=\delta_i+\delta_j-2$ on each nonedge. A pair of excess zero has at least three nonisolated corners within its own array, since there are at least two side edges. A pair of excess one has at least two such corners. With excess two we only use the bound zero. For the three pairs on the remaining labels, a total excess at most three would give at least $3+2+0=5$ nonisolated corners, a contradiction. In particular,

$$
\boxed{\sum_{\{i,j\}\subseteq\{1,\ldots,7\}\setminus\{a,b,c,d\}}\epsilon_{ij}\ge4.} \tag{36}
$$

Thus an alternating cycle is impossible at any point with $D_p^*<4$, regardless of which pairs of the other three lines are grids. This gives a common proof for the alternating cycles in §§3–5 of [the four-patch argument](cycle.md) and the second case of [the mate-matching note](neighbors.md#5-two-further-zero-charge-cases). The finite certificate does not require a new test for (36).
