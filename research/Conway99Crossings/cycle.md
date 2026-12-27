# Four equal patch vectors up to sign

Use the [nine-point patches](patch.md#1-when-a-directed-deficit-cannot-be-one) at a point $p$ of a putative Conway graph. We give an obstruction on four of its seven lines and a consequence for a degree list that occurs in the point test. [中文说明](cycle.zh.md)

For each pair of lines $i,j$ through $p$, let $X_{ij}$ be their four far corners. These 21 sets partition the 84 nonneighbors of $p$. Each nonneighbor determines two points of the neighborhood of $p$ on different lines. Put $h_{ij}=\mathbf1_{T_i\cup T_j\cup X_{ij}}$ and $v_{ij}=Ph_{ij}$, with $P=3I-A+J/9$.

Call $ij$ oriented if its directed deficits are $(2,0)$ or $(0,2)$, and direct it from the end with deficit two. Such a pair is a nonedge in $D_p$. The four corners have two parallel side edges and no diagonal. In particular $v_{ij}$ is one on its corners and zero on $p$ and all fourteen neighbors of $p$. The patch has sixteen internal edges. Hence

$$
\|v_{ij}\|^2=7h_{ij}^\top Ph_{ij}=7(27+9-32)=28. \tag{24}
$$

The [four-bit proof](alternation.md) rules out every alternating cycle below in a single argument. It can replace the separate analyses of the remaining three labels.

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

## 5. When the three remaining pairs are grids

Keep the alternating four patches of §1. Suppose the three remaining labels $i,j,k$ span three grid edges. This too is impossible.

The vector $v$ takes values $\pm1$ on the twelve remaining corners. Each such corner $x$ sees exactly two corners of each cycle patch of sign opposite to $v(x)$, and none of either patch of the same sign. This accounts for $-4v(x)$ in the adjacency equation. In the two other remaining grids $x$ already sees an initial line point. By uniqueness of the exterior neighbor, it sees no corner there. Therefore the two neighbors of $x$ inside its own corner square have opposite signs.

Each of the three $2\times2$ sign arrays thus has opposite entries across either diagonal. Its sign depends on exactly one of the two endpoint labels. In one direction both row sums are zero, and in the other direction they are $2,-2$ in some order. Assign the array to the label with nonzero sums.

At an endpoint $y\ne p$ of a remaining line we have $(Av)(y)=0$. The only possible contributions come from its own row or column of each of the two incident arrays. Each label must therefore be assigned either zero or two arrays. This is impossible with three arrays.

**A third multiset.** The bound (26) holds whenever the seven $(d,a)$ are

$$
(0,0),\quad(0,4),\quad 2\times(2,4),\quad(2,8),\quad 2\times(4,4).
$$

Name these $O,Z,A,B,C,P,Q$, respectively. $O,Z$ are isolated, $P,Q$ are adjacent to all nonisolated vertices other than themselves, and $A,B,C$ are pairwise nonadjacent. Here $e_p=7$, $D_p^*=28-2(21-7)=0$. The nonedges at $O$ point into $O$, and the nonedges at $P,Q,C$ point out of those labels. Again the three remaining pairs $ZA,AB,BZ$ are all mixed or form a directed triangle. In the mixed case the argument of §4 applies, since each of $Z,A,B$ has exactly one double pair and two mixed pairs over $p$.

We will use the following fact. Two oriented patch vectors sharing a label have nonpositive inner product, by the edge count of §2. If two such vectors are opposites, any third oriented vector at that label is orthogonal to both.

Relabel $A,B$ so that $Z$ points to $A$ and $A$ to $B$. Apply (25) at $Z,A,B$ and cancel the two outgoing terms in the zero sums at $A,B$. This gives

$$
v_{OZ}=-v_{ZA}=v_{CA},\qquad
v_{OA}=-v_{AB}=v_{CB}.
$$

At $A$, $v_{CA}$ is orthogonal to $v_{OA}=v_{CB}$. Also $\langle v_{CA},v_{CZ}\rangle\le0$ by the common label $C$, whereas $v_{CA}=-v_{ZA}$ gives the reverse inequality at $Z$. Thus $v_{CA}$ is orthogonal to $v_{CZ}$ too. Taking its inner product with the zero sum at $C$ forces $\langle v_{CA},v_{CO}\rangle=-28$, hence $v_{CO}=-v_{CA}$. Now $O,Z,A,C$ give alternating signs, while $B,P,Q$ span three grid edges. This is the contradiction just proved.

## 6. The other degree-one case

Return to the multiset of §4. If $T$ has no degree-four grid neighbor then each of $P,Q$ must have $O,T$ as its two nonneighbors. Among $T,A,B,C$, each of $A,B$ must have all three other labels as nonneighbors and $TC$ is a grid edge. The mixed case again gives (26).

In the directed case suppose $T$ points to $A$ and $A$ to $B$, swapping $A,B$ if needed. The same cancellations as in §5 give

$$
v_{OT}=-v_{TA}=v_{CA},\qquad v_{OA}=-v_{AB}=v_{CB}.
$$

The two vectors $v_{CA}$ and $v_{CB}$ are orthogonal by the opposite pair at $A$. Yet $v_{CA}+v_{CB}=-v_{CO}$, since these are the only three nonedges at $C$. The two sides have squared norms $56$ and $28$, impossible. This proves (26) for **both** possible graphs of §4.

## 7. Two impossible families

Consider a local graph with degrees $0,0,3,3,4,4,4$. Label the first four vertices $O,Z,T,U$. Neither of the following rows of inactive counts is possible. Stars allow arbitrary values.

$$
\begin{array}{c|cccc|ccc}
 &O&Z&T&U&&&\\ \hline
\mathrm{I}&2&2&*&*&*&*&*\\
\mathrm{II}&0&4&4&4&4&4&4
\end{array} \tag{31}
$$

Indeed $O,Z$ are isolated vertices. Each of the degree-four vertices is adjacent to all four other nonisolated vertices. The only nonedge disjoint from $OZ$ is $TU$, so [(21)](patch.md#1-when-a-directed-deficit-cannot-be-one) gives $v_{OZ}=v_{TU}$. Neither of these two nonedges can have a directed deficit of one. Its isolated corner would have value two on its own patch vector and at most one on the other.

In I each deficit on $OZ$ is at least one by the small inactive-set lemma, hence two. This uses all the deficits at $O,Z$. Relative to $T$ the pairs over $p$ belonging to $O,Z$ therefore have both links. The three grid pairs do too. Each of the two matchings out of this fiber maps five mate pairs to mate pairs. As it is a bijection, it also maps the last pair, from $U$, to a mate pair. Thus the deficit of $U$ against $T$ is zero. Interchanging $T,U$ gives the other deficit zero, contradicting (1).

In II we have $e_p=9$ and $D_p^*=24-2(21-9)=0$. Thus $TU$ is oriented, say from $U$ to $T$. Now $T$ has to send four units to $O,Z$. Again (25) gives $v_{TO}=-v_{TZ}$ and the zero sum at $T$ contradicts (24).
