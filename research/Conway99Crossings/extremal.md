# Local configurations for the equality case

[中文证明](extremal.zh.md) · [Three contractions](contraction.md) · [Restriction on the number of grids](interval.md)

At a point $p$, list each of the seven lines by its grid degree $d$ and inactive count $a$. Write $\Delta_p=\sum_{T\ni p}(E_T-C_T)$, using the notation of [line excess](excess.md) and [patch vectors](cycle.md). In every case on this page $D_p^*=0$. Thus each nonedge has deficits $(1,1)$, called mixed, or $(2,0)$ up to order, directed from two to zero. The number of mixed pairs at a label has the parity of $a$.

Scale inner products by $1/7$. Oriented vectors have squared norm four, and two distinct oriented pairs sharing a label have nonpositive inner product. When every nonedge at a label is oriented, its incoming and outgoing vectors sum to zero separately and the two groups are mutually orthogonal, as in [the contraction argument](contraction.md). Thus neither group can be a singleton. In a group of two the vectors cancel. In a group of three each pair has inner product $-2$.

## 1. Enlarging the set counted in (37)

Include the following points in $N$, in addition to those of [equation (37)](contraction.md). The same bound holds for the two types together.

$$
\begin{array}{c|ccccccc}
 &O&T&U&A&C&D&P\\\hline
(d,a)&(0,0)&(1,4)&(1,4)&(2,4)&(3,6)&(3,6)&(4,4)
\end{array}
$$

In the grid graph $P$ misses one label besides $O$. If it meets both $T,U$, the remaining edges must be a triangle on $A,C,D$, so $P$ misses $A$. Otherwise let it miss $T$. After removing its four edges, the remaining nonisolated vertices $T,A,C,D$ have degrees $1,1,2,2$. Interchange $C,D$ if needed so the path is $T,C,D,A$.

In either case $T,U,A$ are pairwise nonadjacent. All nonedges at $O$ point in, and those at $C,D,P$ point out. Each of $T,U,A$ has two units left against the other two. If the three pairs are mixed, each of the three lines has a double pair at $O$ with both links and two mixed pairs. By [the double-pair lemma](neighbors.md#2-a-double-pair-and-two-mixed-pairs), each contributes at least two to $\Delta_p$.

Otherwise the three pairs form a directed triangle. Suppose $P$ misses $A$ and let $L$ be the predecessor of $A$ in the triangle. Successive cancellations at $L,A,P$ give

$$
v_{OL}=-v_{LA}=v_{AP}=-v_{PO},
$$

contrary to the [alternating-cycle obstruction](alternation.md).

If $P$ misses $T$ and $T\to U\to A\to T$, then $v_{CA}=-v_{UA}$. At $U$ we have $v_{CU}\perp v_{UA}$ but at $C$ we have $v_{CU}\cdot v_{CA}=-2$, impossible.

Finally let $T\to A\to U\to T$. Denote the vectors at $O$ against $T,U,A,P,C,D$ respectively by $X,Y,W,R,F,H$. The zero sums at the labels give

$$
v_{TA}=-X,\quad v_{AU}=-W,\quad v_{UT}=-Y,\quad v_{TP}=-R,\quad
v_{CA}=X,\quad v_{CU}=-X-F,\quad v_{DT}=Y+R,\quad v_{DU}=W+X+F .
$$

Here $X,Y,W$ are pairwise orthogonal, $X\perp R$ and $Y\perp F$. The last three norms give $X\cdot F=Y\cdot R=W\cdot F=-2$. From $H=-(X+Y+W+R+F)$ we get $H\cdot F=-R\cdot F$, so both products vanish. The norm of $H$ now gives $W\cdot R=-2$. In the order

$$
X,\ F,\ W,\ R,\ Y,\ H
$$

the consecutive inner products are $-2$ and the other off-diagonal products vanish. The contraction is again a doubled hexagon. Each line $O$ accounts for at most one such point across **both** types. Every other point included in $N$ contributes at least six units of $\Delta_p$, proving the extension.

## 2. An impossible assignment

Consider the multiset below, naming the first four lines $Z,O,C,B$.

$$
(0,4),\ (1,0),\ (3,6),\ (4,0),\ 3\times(4,4).
$$

Both $O,B$ have zero deficit, so they must be adjacent. The four units at $Z$ all go to $O,B$. The last three degree-four lines miss just $O,Z$, so the three nonneighbors of $C$ are $O,Z,B$. At $B$ we have $v_{CB}=-v_{ZB}$. At $Z$ we have $v_{CZ}\perp v_{ZB}$, whereas at $C$ we have $v_{CZ}\cdot v_{CB}=-2$, a contradiction.

## 3. Five pairwise nonadjacent labels

Each of these rows gives $\Delta_p\ge6$.

$$
\begin{array}{c|ccccccc}
 &T&U&A&B&C&P&Q\\\hline
1&(1,4)&(1,4)&(2,4)&(2,4)&(2,4)&(4,4)&(6,0)\\
2&(1,4)&(1,4)&(2,4)&(2,4)&(2,8)&(4,0)&(6,0)\\
3&(2,4)&(2,4)&(2,4)&(2,4)&(2,4)&(6,0)&(6,0)
\end{array}
$$

The first five labels are pairwise nonadjacent. In the first two rows the additional nonedges are $PT,PU$, as $Q$ is universal and the only neighbor of $T,U$. All charges vanish. Mixed pairs, if present, form an even graph, involving at least three labels. A mixed $(2,4)$ line contributes at least two, since zero excess would require four mixed pairs and a further active pair. If a mixed $(1,4)$ line contributes less than two, it must have four mixed pairs. This forces $A,B,C$ all to be mixed and of type $(2,4)$, already enough.

It remains to rule out the fully oriented cases. Split each label into an outgoing and an incoming copy. Each arrow gives a bipartite edge from its source copy to its target copy. At a vertex of degree two the successive edge vectors are opposites. Two consequences follow.

* Five distinct edges cannot occur successively through four vertices of degree two. Otherwise the first, third and fifth have the same vector $v$. Their six labels are distinct by nonpositivity at a common label. Since both $v,-v$ occur as oriented vectors, each coordinate is $0,\pm1$. The sum is zero and the unscaled squared norm is 28, so there must be 14 positive entries. The three arrays supply only 12. Every other array shares a label with one of the three and thus has nonpositive entries in that vector. The entries on $p$ and its neighbors vanish.
* A component consisting solely of degree-two vertices is impossible. A cycle of length at least six violates the first observation. A four-cycle has four distinct original labels, since an identification across the two sides would create a loop. It violates [the alternating-cycle obstruction](alternation.md).

This disposes of the third row. In row two both $T,U$ point to $P$. Let $T\to U$. Then $v_{TU}=-v_{TP}=v_{UP}$, contradicting nonpositivity at $U$.

In row one the only degree-three vertices are the incoming copies of $T,U$, and every other nonisolated vertex has degree two. A path from one degree-three vertex through degree-two vertices cannot return to the same vertex, or its first and last vectors would agree up to sign despite their inner product $-2$. The twelve edges therefore split into three paths between the two degree-three vertices. The path through $P$ has length two. Each other path has length at most four. This accounts for at most ten edges, impossible.

## 4. One degree-one line

The following assignment also gives $\Delta_p\ge6$.

$$
(1,4),\quad 3\times(2,4),\quad(3,6),\quad(4,0),\quad(6,0).
$$

Call these $T,A,B,C,D,P,Q$. The line $Q$ is universal. The line $P$ misses $T$ and one other line. If it misses $D$, all three of $A,B,C$ already have their neighbors $P,Q$, leaving $D$ unable to reach degree three. Thus let $P$ miss $A$. Both $T,A$ point to $P$. All three nonedges at $D$ point out, including $DT$. Any mixed pairs involve at least three of $T,A,B,C$, each contributing at least two, since $T$ has a double pair and so cannot have four mixed pairs.

If all pairs are oriented, the bipartite graph in §3 has eleven edges. The only degree-three vertices are the outgoing copy of $D$ and the incoming copy of $T$. All other nonisolated vertices have degree two. The two degree-three vertices are already connected by $DT$. The other two paths have length at most four each, accounting altogether for at most nine edges, a contradiction.
