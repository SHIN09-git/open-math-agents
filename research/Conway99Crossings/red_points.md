# Intersecting red lines imply at most 95 grids

[中文](red_points.zh.md) · [Row bounds](red_rows.md) · [Tips of crossings](double_hits.md) · [Optional arithmetic check](red_points.py) · [Index](README.md)

Suppose an $\operatorname{srg}(99,14,1,2)$ exists. Call its triangles lines and its induced $3\times3$ rook graphs grids. Write $g$ for the total number of grids and $e_p,d_T$ for the counts through a vertex $p$ and a line $T$, respectively. A line is red if $d_T=6$.

**Theorem.** If two red lines meet then $g\le95$. Also, if $g\ge91$ then every vertex $p$ on any red line satisfies

$$
\boxed{g+e_p\le108.}
$$

Both proofs are by hand. The first compares the rows parallel to the two lines. The second keeps the three slacks in a row separate to obtain a pointwise identity. Neither uses the four-line theorem, the vertex bound or the external red-line exclusion computation.

## 1. Twelve rows parallel to a red line

By the [row bounds](red_rows.md), two parallel red lines in a grid imply $g\le90$. Assume $g\ge91$ below. Fix a red line $T$. At each point of $T$, the six other lines determine the six grids on $T$ without repetition. Thus the twelve other rows of those grids partition the 36 external neighbours of $T$. Denote these rows by $\mathcal U_T$ and put

$$
E(L)=\sum_{x\in L}e_x,\qquad S_T=\sum_{U\in\mathcal U_T}d_U.
$$

Degree five is impossible and none of these rows is red, so $S_T\le48$. By [Section 1 of the row bounds](red_rows.md),

$$
E(U)\le 15+3d_U\le27,\qquad
\sum_{U\in\mathcal U_T}E(U)=3g+E(T). \tag{1}
$$

Here is a reminder of the two arguments. In a grid $G$ with red row $T$ take another row $U$ and write $V_j$ for the three columns. Set $d_j=d_{V_j}$ and $y_j=U\cap V_j$. The number of grids meeting $G$ just in $y_j$ is

$$
x_j=e_{y_j}+1-d_U-d_j,
$$

since only $G$ contains both the row and the column. Each such crossing can be assigned a hit on each of the other two rows or on each of the other two columns. A red line cannot be hit. Thus every crossing centred on $U$ hits columns. The [tip bound](double_hits.md) allows at most $12-2d_j$ hits on $V_j$ at tip $y_j$ in this grid. Consequently

$$
s(U,V_j)=12-2d_j-\sum_{k\ne j}x_k\ge0,\qquad
\sum_j s(U,V_j)=2(15+3d_U-E(U)). \tag{2}
$$

This proves the first assertion in (1). For the second, a vertex outside a grid has one neighbour in it and a vertex inside has four. Thus

$$
\sum_{z\sim p}e_z=g+3e_p. \tag{3}
$$

Sum over the three points of $T$ and subtract $2E(T)$.

## 2. The four cells off the two red lines

Suppose red row $T$ and red column $V$ meet at $p$, determining a grid $Q$. Put $a=E(T)-e_p$ and $b=E(V)-e_p$. Among the seven lines through $p$, the pairs involving $T$ or $V$ give $6+6-1=11$ distinct grids, so $e_p\ge11$.

Consider $z\in Q$ on neither $T$ nor $V$. A crossing centred at $z$ would hit $T$ if it hit rows and $V$ if it hit columns. Hence no such crossing exists. Writing $I,J$ for the row and column of $z$ gives

$$
e_z=d_I+d_J-1\le7.
$$

Let $D$ be the sum of $4-d_L$ over the other two rows and the other two columns. The sum of $e_z$ over the four cells is $28-2D$, as each line occurs twice. Thus the two rows of $\mathcal U_T$ in $Q$ contribute $b+28-2D$ together. The other ten rows contribute at most 270. By (1),

$$
3g+e_p+a\le298+b-2D.
$$

Interchanging $T,V$ interchanges $a,b$. Hence

$$
3g+e_p+|a-b|+2D\le298,\qquad 3g\le287.
$$

This gives $g\le95$. In particular the red lines are pairwise disjoint for $g\ge96$. $\square$

## 3. The slack at one point of a red line

Fix just one red line $T$. Put

$$
B_T=60+S_T-g,\qquad
M_T=\sum_{U\in\mathcal U_T}(15+3d_U-E(U))=3B_T-E(T)\ge0.
$$

Fix $p\in T$. In each grid $G$ on $T$, denote the column through $p$ by $V_G(p)$. Let $s_p$ be the sum of the twelve terms in (2) using this column, one for each row $U\in\mathcal U_T$. We claim that

$$
\boxed{4(B_T-e_p)=M_T+\tfrac12s_p.} \tag{4}
$$

Expand (2) in a single row,

$$
s(U,V_j)=10-3d_j-E(U)+e_{y_j}+2d_U+\sum_k d_k.
$$

The six columns at $p$ have total degree $2e_p-6$. Each grid on $p$ contributes two lines, and we subtract the six occurrences of $T$. Each column is used for two rows. The sum of column degrees over all six grids is $2E(T)-18$, also used twice. The twelve points $y_j$ are exactly the neighbours of $p$ outside $T$, with total $g+4e_p-E(T)$ by (3). Thus

$$
\begin{aligned}
s_p
&=120-6(2e_p-6)-(3g+E(T))\\
&\quad+g+4e_p-E(T)+2S_T+2(2E(T)-18)\\
&=2(B_T+E(T)-4e_p).
\end{aligned}
$$

This gives (4). Both slacks are nonnegative, so $e_p\le B_T\le108-g$. If even one point attains $B_T$, then $M_T=0$ and $E(T)=3B_T$. All three points attain $B_T$. $\square$

For example, when $g\ge100$, every point on a red line belongs to at most eight grids. To bring the global bound down to 99 it therefore suffices to exclude ten or more grids through a point off all red lines. Indeed, $g\ge100$ would then give $e_p\le9$ everywhere, contradicting $\sum_p e_p=9g$.

Run `python -B red_points.py` for [optional arithmetic checks](red_points.py). They cover 44,285 row assignments, 256 assignments of degrees to the other four lines and the affine coefficients in (4). The crossing arguments and the graph-theoretic hypotheses of these identities are proved above.
