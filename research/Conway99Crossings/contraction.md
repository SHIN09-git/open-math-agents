# A restriction across the three points of a line

[中文证明](contraction.zh.md) · [Patch vectors](cycle.md) · [Line excess](excess.md) · [Small independent check](contraction.py)

Let $O$ be a line with $(d_O,a_O)=(0,0)$ in a putative $\operatorname{srg}(99,14,1,2)$. There are twelve active triangles across its three fibers. Each point of $O$ gives a perfect matching on these twelve triangles by pairing their vertices that are mates in its fiber. The three matchings are edge-disjoint. An edge in two of them would link two active mate pairs, giving a grid on $O$.

For a point $p\in O$, contract the matching at $p$. On the six resulting vertices keep all twelve edges of the other two matchings, with multiplicities. Denote this multigraph by $H_p(O)$. A **doubled hexagon** means a simple six-cycle with every edge repeated twice.

**Proposition.** For any three edge-disjoint perfect matchings on twelve vertices, at most one of the three contractions is a doubled hexagon.

Suppose contracting the first matching gives such a hexagon, with the six groups numbered cyclically. For the second matching let $m_i$ be its number of edges between groups $i$ and $i+1$. Every group contains two vertices, so $m_{i-1}+m_i=2$. There are two possibilities.

* If the numbers alternate between two and zero, the second matching pairs three disjoint pairs of groups. Contract it. Across a gap where $m_i=0$, the third matching gives two disjoint edges joining the two neighboring pairs of groups. No other edges join these pairs of groups, since there are six groups in the cycle. Each edge is single in the contraction.
* If all numbers are one, write $e_i$ for the edge of the second matching in gap $i$. After its contraction the first matching gives the simple six-cycle on the $e_i$. For a doubled hexagon the third matching must give a second copy of precisely that cycle. For gap $i$ the third edge joins one of $e_{i-1},e_i$ to one of $e_i,e_{i+1}$. It must share exactly one endpoint with the original $e_i$, since sharing neither produces a chord and sharing both repeats the edge. At a group, the second and third matchings either use the same endpoint for each of the two incident gaps or swap the endpoints for both gaps. At least one group uses the same endpoints. At such a group $i$, neither incident edge of the third matching can join $e_{i-1}$ to $e_i$ after contraction. Only these two gaps could do so, a contradiction.

The argument is symmetric in the last two matchings. This proves the proposition.

## A local assignment where this matters

Let $N$ count the points whose seven pairs $(d,a)$ have the following multiset, naming the lines as indicated.

$$
\begin{array}{c|ccccccc}
 &O&T&U&A&B&P&Q\\\hline
(d,a)&(0,0)&(1,4)&(1,4)&(2,4)&(2,8)&(4,4)&(4,4)
\end{array}
$$

Let $Z$ count the **lines** with $(d,a)=(0,0)$. For $\Delta_p=\sum_{L\ni p}(E_L-C_L)$, where $E_L$ is the line excess and $C_L$ its charge, we prove

$$
\boxed{N\le Z+\frac16\sum_{p\text{ counted by }N}\Delta_p
       \le Z+D-\frac12\sum_L C_L.} \tag{37}
$$

Here $D=\sum_p D_p^*$ is the total excess. The last step uses $\sum_p\Delta_p=6D-3\sum_L C_L$. This is a restriction across different points of the graph. It does not require a numerical certificate.

### 1. A directed triangle or six units of excess

The line $O$ is isolated in $D_p$. Each of $P,Q$ misses one further label. Since each of $T,U$ is joined to just one label, those two additional nonedges must be a matching, say $TP,UQ$. The five labels $O,T,U,A,B$ are pairwise nonadjacent. We have $e_p=7$ and $D_p^*=28-2(21-7)=0$.

All nonedges at $O$ point into it, and all those at $P,Q,B$ point out. Each of $T,U,A$ has two units left for its two partners in this triangle. Their three pairs therefore all have deficits $(1,1)$ or form a directed triangle.

In the first case each of $T,U,A$ has a double with two links at $O$ and two mixed pairs with one link each. [The double-pair argument](neighbors.md#2-a-double-pair-and-two-mixed-pairs) gives $E\ge2$ on each. All charges vanish and $\Delta_p\ge6$.

### 2. The Gram matrix in the directed case

Use the [patch vectors](cycle.md), with inner products scaled by $1/7$, so all oriented vectors have squared norm four. At a common label the scaled inner product is minus the number of edges between the two corner arrays. If all incident nonedges are oriented, incoming and outgoing vectors sum to zero separately. Indeed an outgoing array consists of inactive mates in the other two fibers. An incoming array consists of active vertices there. No edge can pass between them, so the two sums are orthogonal and add to zero.

Interchange $T,U$ and $P,Q$ together if needed, so $T\to U\to A\to T$. Abbreviate the six vectors at $O$ by

$$
X=v_{OT},\qquad Y=v_{OU},\qquad W=v_{OA},\qquad
C=v_{OB},\qquad R=v_{OP},\qquad S=v_{OQ}.
$$

At $T,U,A$ the outgoing vectors cancel in pairs. Similarly at $P,Q$. Thus

$$
v_{TU}=-X,\quad v_{UA}=-Y,\quad v_{AT}=-W,\quad
v_{TP}=-R,\quad v_{UQ}=-S .
$$

The incoming sums at $T,U$ give $v_{BT}=W+R$ and $v_{BU}=X+S$. Their norms give $\langle W,R\rangle=\langle X,S\rangle=-2$. Orthogonality between incoming and outgoing vectors at $T,U,A$ gives

$$
X\perp Y,\quad Y\perp W,\quad W\perp X,\quad X\perp R,\quad Y\perp S .
$$

Put $a=-\langle W,S\rangle$, $b=-\langle Y,R\rangle$ and $c=-\langle R,S\rangle$. They are nonnegative. From $C=-(X+Y+W+R+S)$ we obtain

$$
4=\|C\|^2=20-2(4+a+b+c),\quad
0\ge\langle C,R\rangle=-2+b+c,\quad
0\ge\langle C,S\rangle=-2+a+c.
$$

Consequently $a=b=2$ and $c=0$. The six vectors in cyclic order

$$
X,\ S,\ W,\ R,\ Y,\ C
$$

have inner product $-2$ at consecutive positions and zero at all other distinct positions.

### 3. Interpreting the matrix

Each of these six vectors corresponds to a contracted pair of active triangles of $O$. Its four corners are their vertices in the two other fibers. Between different arrays no matching edge can occur across those fibers, because the active triangles match to themselves. The edges between arrays are exactly the mate edges in the other two fibers. Their numbers are the negatives of the scaled inner products just computed. Thus $H_p(O)$ is a doubled hexagon.

Each line $O$ can account for at most one directed case, by the proposition. Each remaining point counted by $N$ contributes at least six units of $\Delta_p$. This proves (37).

## A finite cross-check

The [standalone check](contraction.py) fixes the first matching and a cyclic ordering of its six pairs. It generates the other two labeled perfect matchings with edges between consecutive groups and keeps those producing two edges per gap in total. This gives **1,280 ordered pairs**. None has a second doubled-hexagon contraction. This small check is supplementary to the proof.
