# Further restrictions from the mate matchings

All configurations below refer to the seven lines at a single point $p$ of a putative Conway graph. We use [directed deficits](README.md#1-lines-grids-and-deficits), [line charges](excess.md), [patch vectors](cycle.md) and [the twelve-corner obstruction](resolution.md). Put $J=\sum_{T\ni p}(E_T-C_T)$. The letter $J$ in this note is a scalar. [中文证明](neighbors.zh.md)

## 1. One impossible assignment

Suppose the degrees are $0,0,2,3,3,4,4$ and the first three inactive counts are $2,2,3$. This is impossible, irrespective of the other counts.

Call the first three labels $O,Z,A$. Both degree-four vertices are adjacent to all the other nonisolated vertices, so the only grid neighbors of $A$ are those two vertices. Each degree-three line has just $O,Z,A$ as nonneighbors. On the three pairs among $O,Z,A$, both deficits are positive by the [small inactive-set lemma](README.md#2-a-local-obstruction-for-small-inactive-sets). This uses all the deficits of $O,Z$. The two deficits of $A$ facing them cannot be two, since a double with a link requires at least four inactive vertices. Therefore $A$ has one unit left.

For either degree-three line, the pairs from $O,Z$ over $p$ have both links by the reverse-deficit rule. Together with the three grid pairs, this accounts for five of the six pairs in each matching. The last pair must also map to a mate pair, as in [case I of (31)](cycle.md#7-two-impossible-families). Thus $A$ has zero deficit against each degree-three line. This leaves nowhere for the last unit.

## 2. A double pair and two mixed pairs

Suppose a line $T$ with $a_T=4$ has at $p$ a double pair with both links and two mixed pairs with one link each. Then $E_T\ge2$. If $E_T=2$, the two isolated corners corresponding to the mixed pairs are mates in the **same** fiber of $T$.

Indeed, zero excess would give one double pair in each fiber, impossible by the [zero-excess description](excess.md#1-where-the-excess-occurs). Denote the images of the double pair in the two other fibers by $D_1,D_2$. Across those two fibers the matching takes $D_1$ entirely off $D_2$, by the small inactive-set lemma. As there are exactly four inactive points in each fiber, this matching must exchange the two points of each $D_i$ with the two remaining inactive points in the other fiber.

If the remaining two inactive points are separate in both fibers, then $D_1,D_2$ each lack one link and none of the four mixed pairs in those two fibers can link across. Just two of these mixed pairs link back to the fiber over $p$. This gives $E_T\ge4$. If the remaining two are mates in both fibers, the mixed pairs over $p$ have no possible links. Thus for $E_T=2$ they are mates in exactly one fiber. Both mixed pairs over $p$ must link to the other fiber. The two isolated corners are the inactive images in the fiber to which neither pair links, proving the claim.

## 3. Two small lines in a five-vertex clique of nonedges

In either of the following lists of $(d,a)$ we have $J\ge4$.

$$
\begin{array}{c|ccccc|cc}
 &O&Z&A&B&C&P&Q\\ \hline
\mathrm{I}&(0,2)&(0,2)&(2,4)&(2,4)&(2,8)&(4,4)&(4,4)\\
\mathrm{II}&(1,2)&(1,2)&(2,4)&(2,4)&(2,8)&(4,4)&(6,0)
\end{array}
$$

In I the two degree-four lines meet every other nonisolated vertex in $D_p$. In II the red line uses the only grid incidences of $O,Z$, so $P$ has its four grid edges against $Q,A,B,C$. In both cases the first five labels are pairwise nonadjacent, $D_p^*=0$, and all charges vanish. Each nonedge incident with $C,P,Q$ points out of that label.

The pair $OZ$ has both deficits one. Each of $O,Z$ has one unit left, used against $A$ or $B$ on a mixed pair. If they choose different labels, both $A,B$ have mixed pairs. With $a=4,d=2$ this rules out zero excess on either, so $J\ge4$.

Otherwise both choose $A$, say. The pair $AB$ must point out of $A$. Thus $A$ has the pattern of §2, with a double pair at $B$ and the two mixed pairs at $O,Z$. If $J<4$, then $E_A=2$ and $E_O=E_Z=0$. By §2, $x_{AO}$ and $x_{AZ}$ are mates and share a base point. The [exchanges at the two small lines](excess.md#2-two-tests-at-one-point) make both adjacent to $x_{OZ}$ too. This contradicts $\lambda=1$.

## 4. Three lines with four inactive vertices

Suppose the multiset is

$$
(0,0),\quad(1,4),\quad(2,4),\quad(3,4),\quad 3\times(4,4).
$$

Then $J\ge6$. Write $O,T,A,B$ for the first four labels. The last three each have just one nonneighbor besides $O$. Among $T,A,B$ the nonedge degrees remaining after removing $O$ are $4,3,2$. These require all three nonedges within $T,A,B$ and the three available incidences on the last three labels.

Here $D_p^*=24-2(21-9)=0$. The nonedges at $O$ point into $O$ and those at the last three labels point out. Thus $T,A,B$ form either a directed triangle or three mixed pairs. A directed triangle is impossible, since the two outgoing vectors at $B$ would cancel by (25), leaving its third oriented vector zero. In the mixed case §2 applies to all three lines. If all three excesses were two, the three isolated corners would be pairwise adjacent, and each pair would already have a common neighbor at the base point of its fiber. This violates $\lambda=1$. Therefore their excesses sum to at least eight. Only $B$ has a positive charge, equal to two.

## 5. Two further zero-charge cases

**First list.** For $(0,0),(0,4),2\times(2,4),2\times(3,6),(4,4)$ we have $J\ge6$. Call the labels $O,Z,A,B,C,D,P$ in this order. $P$ is adjacent to $A,B,C,D$ in $D_p$. Those four induce a path with $C,D$ internal. After naming its ends, the remaining nonedges among them are $AB,AC,BD$. Here $D_p^*=28-2(21-7)=0$. The nonedges at $O$ point into it and those at $P,C,D$ point out. If $Z,A,B$ are mixed on their three pairs, §2 applies to each. Otherwise suppose $Z$ points to $A$, naming $A,B$ and $C,D$ accordingly. The cancellations (25) at $Z,A$ give $v_{CA}=-v_{ZA}$. As in [§5 of the alternating-vector proof](cycle.md), $v_{CA}$ is orthogonal to $v_{CZ}$ by the two opposite inequalities at $C,Z$. But $C$ has just three nonzero vectors of squared norm 28 and their sum vanishes. No two can be orthogonal.

**Second list.** For $(0,0),2\times(1,6),2\times(2,4),2\times(4,4)$ we have $J\ge2$. Write the labels $O,T,U,A,B,P,Q$. Each degree-four line misses just one vertex besides $O$ and must miss at least one of $T,U$, since each of $T,U$ has just one neighbor and neither can be joined to both degree-four lines. More explicitly, at most two of the four pairs between the two degree classes are edges, and at most two are nonedges. Thus they form a matching of edges and a matching of nonedges. Name the latter $TP,UQ$. The six pairs among $T,U,A,B$ are nonedges.

Again $D_p^*=28-2(21-7)=0$. Suppose $J=0$. All nonedges are oriented. Indeed $A,B$ cannot have mixed pairs by their degree and zero excess, while $O,P,Q$ have none by their counts. The only possible mixed pair left would be $TU$, impossible by parity. All pairs at $O$ point into $O$, while those at $P,Q$ point out. On the four labels $T,U,A,B$ the outdegrees are $2,2,1,1$. Suppose $T$ points to $U$. Then $U$ points to $A,B$, and we can name $A,B$ so that $T$ points to $A$, $A$ points to $B$ and $B$ points to $T$.

At any label with all nonedges oriented, the incoming and outgoing vectors sum to zero **separately**. Indeed the corners of an incoming array are active in the two other fibers and those of an outgoing one form inactive mate pairs. Matching edges preserve activity and mate edges on the latter pairs stay within them. There are no edges between the two arrays, so their vectors are orthogonal by [the shared-label inner product](cycle.md#2-a-local-source-of-opposite-vectors). Their two sums are orthogonal and add to zero.

Consequently $v_{OB}=-v_{BT}=v_{TP}=-v_{PO}$. The remaining labels $U,A,Q$ have $AQ$ a grid edge and $UA,UQ$ oriented in opposite directions at $U$. A corner in $X_{UA}$ has no neighbor in $X_{UQ}$ by the previous paragraph and none in $X_{AQ}$ by the grid property. It has one neighbor inside $X_{UA}$. The [parity argument on the four alternating arrays](cycle.md#1-alternating-signs) contradicts the adjacency equation.
