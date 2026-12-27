# Four equal patch vectors up to sign

Use the [nine-point patches](patch.md#1-when-a-directed-deficit-cannot-be-one) at a point $p$ of a putative Conway graph. We give an obstruction on four of its seven lines and a consequence for a degree list that occurs in the point test. [中文说明](cycle.zh.md)

For each pair of lines $i,j$ through $p$, let $X_{ij}$ be their four far corners. These 21 sets partition the 84 nonneighbors of $p$. Each nonneighbor determines two points of the neighborhood of $p$ on different lines. Put $h_{ij}=\mathbf1_{T_i\cup T_j\cup X_{ij}}$ and $v_{ij}=Ph_{ij}$, with $P=3I-A+J/9$.

Call $ij$ oriented if its directed deficits are $(2,0)$ or $(0,2)$, and direct it from the end with deficit two. Such a pair is a nonedge in $D_p$. The four corners have two parallel side edges and no diagonal. In particular $v_{ij}$ is one on its corners and zero on $p$ and all fourteen neighbors of $p$. The patch has sixteen internal edges. Hence

$$
\|v_{ij}\|^2=7h_{ij}^\top Ph_{ij}=7(27+9-32)=28. \tag{24}
$$

## 1. Alternating signs

Suppose four different lines $a,b,c,d$ through $p$ have oriented pairs $ab,bc,cd,da$ with

$$
v_{ab}=-v_{bc}=v_{cd}=-v_{da}=v.
$$

**Claim.** The other three vertices of $D_p$ cannot span two grid edges and one oriented nonedge.

The vector $v$ has values $1,-1,1,-1$ respectively on the four corner sets around the cycle. It vanishes on every other corner set with a label in the cycle. Indeed, if a corner outside the four indicated sets has label $a$, it sees a point of line $a$. Both $v_{ab}$ and $v_{da}$ are nonpositive there, yet they are opposites. The same argument works at each label.

Only the twelve corners on the remaining three labels are left. Each lies outside all four patches, so $v$ and $-v$ are both at most one there. By (24), after accounting for sixteen entries of absolute value one, **all twelve remaining entries have absolute value one**.

Suppose the three labels are $i,j,k$, with $ik,jk$ grid edges and $ij$ oriented. Take $x\in X_{ij}$. In each of the four patches around the cycle, $x$ sees no point of the two initial lines. It has $1-v_{st}(x)$ neighbors in $X_{st}$ for that patch. Thus $x$ has $0,2,0,2$ neighbors in those four sets in some cyclic order, an even total. In each grid $ik,jk$ it already sees an initial line point, so it sees no corner there. In $X_{ij}$ it sees exactly one point. All other entries of $v$ are zero.

It follows that $(Av)(x)$ is odd. This contradicts $Av=-4v$ and proves the claim.

## 2. A local source of opposite vectors

Suppose two pairs $ij,ik$ are both oriented out of $i$, with $a_i=4$. Then

$$
v_{ij}+v_{ik}=0. \tag{25}
$$

Indeed the two mate pairs over $p$ in question account for all four inactive vertices. Each goes to a mate pair in each of the other two fibers. By the [four-inactive-vertex argument](README.md#2-a-local-obstruction-for-small-inactive-sets), the matching between those two fibers sends the images of each pair to the images of the **other** one. This gives four edges between $X_{ij}$ and $X_{ik}$.

For patches sharing line $i$, each corner in $X_{ij}$ sees exactly one point of the two initial lines $i,k$. Thus $h_{ij}^\top v_{ik}$ is the negative of the number of edges between the corner sets. It is at most $-4$. As $P^2=7P$, (24) gives

$$
\|v_{ij}+v_{ik}\|^2\le28+28-2\cdot7\cdot4=0.
$$

## 3. A seven-line consequence

Suppose the pairs $(d_T,a_T)$ through a point have multiset

$$
(0,0),\qquad 3\times(2,4),\qquad 3\times(4,4).
$$

Then the three degree-two lines each have $E_T\ge2$. In particular

$$
\boxed{\sum_{T\ni p}(E_T-C_T)\ge6.} \tag{26}
$$

Write $O$ for the isolated vertex, $T_0,T_1,T_2$ for the degree-two vertices and $B_0,B_1,B_2$ for the degree-four vertices. Among the six vertices other than $O$, the nonedge degrees are $3,3,3,1,1,1$. The first three must use all three of their internal pairs and all three available nonedge incidences on the last three. Consequently the remaining nonedges are the triangle of $T$'s and a matching $T_iB_i$, after relabeling.

Here $e_p=9$ and $D_p^*=24-2(21-9)=0$. Every nonedge at $O$ is directed into $O$, and $B_iT_i$ is directed from $B_i$ since $a_{B_i}=4$. Each $T_i$ therefore has two units left for the two other $T$'s. Either all three of those pairs are mixed, or they form a directed triangle.

In the directed case choose cyclic indices with $T_i$ directed to $T_{i+1}$. By (25) at $T_0$ and the zero sum of patch vectors at $T_1,B_1$,

$$
v_{O,T_0}=-v_{T_0,T_1}=v_{T_1,B_1}=-v_{B_1,O}.
$$

For the middle equality use (25) at $T_1$ first, cancelling its two outgoing terms. The remaining three vertices $T_2,B_0,B_2$ span two grid edges and the oriented pair $B_2T_2$. This violates §1.

Thus all three pairs of $T$'s are mixed. A degree-two line with $a=4$ and zero excess cannot have a mixed pair. Indeed the [zero-excess description](excess.md#1-where-the-excess-occurs) would require four mixed pairs and at least one further pair in a fiber with just four pairs outside grids. Hence each $T_i$ has positive excess, which is even by (11). All seven $C_T$ vanish in this configuration, proving (26).

## 4. The degree-one line has a degree-four grid neighbor

Suppose the seven $(d,a)$ are

$$
(0,0),\quad (1,4),\quad 2\times(2,4),\quad (3,6),\quad 2\times(4,4).
$$

Assume the degree-one vertex of $D_p$ is adjacent to a degree-four vertex. We claim that (26) holds again.

Call the lines $O,T,A,B,C,P,Q$ in the displayed order, with $TQ$ the grid edge. Besides the six nonedges at $O$, the nonedges are, up to interchanging $A,B$,

$$
TA,\ TB,\ AB,\ TP,\ AQ,\ TC,\ BC.
$$

Indeed after using the nonedges at $O,T$ the remaining nonedge degrees on $A,B,C,P,Q$ are $2,2,1,0,1$. The resulting path has $A,B$ as its internal vertices.

Here $e_p=8$ and $D_p^*=26-2(21-8)=0$. Every nonedge at $O$ is directed into $O$. All nonedges at $P,Q,C$ are directed out, by their inactive counts. Each of $T,A,B$ has two units left to distribute on the triangle among them. If those three pairs are mixed, then each of the three lines has at least one double pair over $p$ (the one at $O$), and two mixed pairs. Zero excess would force the common double count to be one, which is impossible. All charges vanish and (26) follows by parity.

Suppose instead this is a directed triangle. Write $L$ for the predecessor of $A$ and $x_L=v_{OL}$. By (25) at $L,A,Q$ and the zero sum at $A$,

$$
x_L=-v_{LA}=v_{AQ}=-v_{QO}.
$$

For $L=T$ the remaining labels $B,P,C$ have just one nonedge $BC$, oriented. This contradicts §1.

For $L=B$ the other three labels are $T,P,C$ with $TP,TC$ oriented and $PC$ a grid. As in §1, the twelve remaining entries have absolute value one. Each $x\in X_{TP}$ has an even number of neighbors on the four cycle blocks, one inside $X_{TP}$ and none in $X_{PC}$. The equation $Av=-4v$ therefore forces an odd number of neighbors in $X_{TC}$. This requires at least four edges between $X_{TP}$ and $X_{TC}$.

In fact there are exactly two. Relative to $T$, the mate pairs at $O$ and at the successor of $T$ are double and have both links. Their images use all four inactive vertices in each of the other two fibers. Remove them and the grid pair. The remaining six vertices in each fiber are active, grouped over $p$ in three pairs, two of which come from $P,C$. In either of the other fibers the images of these three pairs form three classes of size two. No class contains mates, since an active pair outside the grids cannot have a link. Thus the mate matching has exactly one edge between any two classes, giving one $P,C$ edge per fiber. Between the two fibers, each image of a point of $P$ is matched to the image of the same point by activity. There are no further $P,C$ edges. This contradiction proves (26) for the second multiset.
