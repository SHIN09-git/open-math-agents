# A cut identity for seven labels and the lower bound 1,308

[中文证明](cuts.zh.md) · [162 local cases](cuts/bound_shapes.txt) · [Integer coefficients](cuts/) · [Python](cuts.py) · [C++20](incidence/cuts.hpp) · [Index](README.md)

Suppose an $\operatorname{srg}(99,14,1,2)$ exists. Let $n$ count unordered pairs of disjoint triangles with exactly two edges between them. Then

$$
\boxed{n\ge1308.}
$$

Call a triangle a line and an induced $3\times3$ rook graph a grid. A red line, one on six grids, implies $n\ge1350$ by the [twenty-line count](red_cube.md). Assume henceforth there are no red lines. We strengthen the [bound of 1,305](mates.md) by combining local matching restrictions with an identity for sums of vectors. Section 3 works out the two key tables by hand.

## 1. How many marked lines can use the same point excess?

At a fixed point $p$ label the seven lines through it by $0,\ldots,6$. Write $d_i$ for the number of grids on line $i$. The graph $D_p$ joins lines lying on a common grid. Write $F$ for its complement. Pairs `ij` below are edges of $F$.

Each point of line $i$ has twelve neighbours off the line. These form three fibres $A,B,C$, with $A$ corresponding to $p$. Adjacent vertices within a fibre are mates. The edges between any two fibres form a perfect matching. A vertex in no triangle transversal to the three fibres is inactive. Each fibre has $a_i$ inactive vertices. Removing the grids on $i$ leaves $r=6-d_i$ mate pairs per fibre. A matching preserves a mate pair if its images are mates, contributing one link. Otherwise it splits the pair.

For $j\in N_F(i)$, mate pair $j$ consists of the two points of $j$ other than $p$. Recall the [basic counts](README.md) and [line excess](excess.md).

* $x_j=t_{ij}$ counts inactive vertices in this pair. The pair splits in $y_j=t_{ji}$ of the two matchings from $A$.
* $\epsilon_{ij}=t_{ij}+t_{ji}-2\ge0$. Thus the pair has at most $x_j$ links. The same restriction holds in each fibre.
* $D_p^*=\sum_{ij\in E(F)}\epsilon_{ij}=\sum_i(d_i+a_i)-42$. The sum of excesses incident with line $i$ over its three points is $E_i=3a_i-2f_i$, where $f_i$ counts links outside the grids over all three matchings.

As in the [parity argument](odd.md), mark all lines of type $(d_i,a_i)=(0,3)$. Let $k_p$ count marks at $p$. Say a mark is hit at $p$ if it is incident with a positive $\epsilon$ there. Every marked line has positive odd $E_i$, so is hit at least once.

**At most $D_p^*$ marks are hit at $p$.** For $\epsilon_{ij}=1$ the deficits are one and two. On the side giving two, the pair has two inactive vertices and a link. This requires at least four inactive vertices by the [small inactive set lemma](README.md), so at most one endpoint is marked. For $\epsilon_{ij}=2$ we can pay for both endpoints. Sum over the edges.

We may therefore strengthen the point correction to

$$
H_p=k_p-3\min(k_p,D_p^*),\qquad \sum_pH_p\le0. \tag{1}
$$

Indeed $\sum_p k_p$ is three times the number of marked lines, while $\sum_p\min(k_p,D_p^*)$ is at least the number of marked lines.

## 2. Corner vectors and three local tests

For $e=ij\in E(F)$ take one point other than $p$ on each of the two lines. Their common neighbour other than $p$ gives one of the four corners in $X_e$. Let $b_e$ indicate the union of the two lines and these four corners. With $M$ the adjacency matrix and $J$ the all-ones matrix, write

$$
P=3I-M+J/9,\quad v_e=Pb_e,\qquad [u,v]=u^\top v/7.
$$

The [nine-vertex identities](patch.md) and [corner products](oriented.md) give $P^2=7P$ and $Mv_e=-4v_e$. Each $v_e$ is integral and vanishes on $p$ and its neighbours. At every label $i$, $\sum_{e\ni i}v_e=0$. For two edges sharing just one label,

$$
-[v_e,v_f]=|E(X_e,X_f)|=:w(e,f).
$$

Fix $i$. The four images of mate pair $j$ in $B,C$ form $X_{ij}$. Edges to other groups come from mate edges of split pairs in $B$ or $C$, or from the matching between these fibres. In that matching active vertices keep their source labels. In each far fibre the mate edges on split labels form a loopless multigraph of degree two on every split label. Two split pairs give a double edge and three give a triangle.

For $s=t_{ij}+t_{ji}$ equal to two or three, the corners have $4-s$ row or column edges and no diagonals. Thus $[v_e,v_e]=2s$ by the [norm formula](mates.md). Write $i\to j$ for $(t_{ij},t_{ji})=(2,0)$. At $i$ an outgoing group keeps its mate edges in both far fibres, while all vertices of an incoming group are active. Consequently incoming and outgoing groups have no edges between them and their vectors are orthogonal.

**Three-term sums.** If all edges at $i$ are arrows, the incoming and outgoing sums vanish separately. A group of two gives opposite vectors. In a group of three the scaled squared norms are four and every product is $-2$. Finding orthogonal opposites for two of these terms is a contradiction.

**Squared norm fourteen.** Suppose all edges at $i$ are arrows except for one edge $e$ with $s=3$, and one direction has just one arrow $h$. Taking the product of the sum at $i$ with $v_h$ gives $[v_e,v_h]=-4$. Thus $z=v_e+v_h$ satisfies

$$
Mz=-4z,\qquad z^\top z=7(6+4-8)=14.
$$

Since $z$ has sum zero and integral entries, its positive entries sum to at most seven. An entry of absolute value at least two would require a neighbour sum of absolute value at least eight. Hence there are seven entries of each sign, all of absolute value one. Each negative vertex sees at least four positive vertices. This accounts for at least $7\binom42=42$ common neighbours counted over pairs of positive vertices, already the maximum $2\binom72=42$. No two positive vertices can share a neighbour of value zero.

But $X_e$ has only one row or column edge. Its two isolated corners share a row or column endpoint and have value two in $v_e$. Each has at most one neighbour in $X_h$. For an outgoing $h$ the mate edges of $X_h$ stay inside the group. For an incoming $h$ the matching between $B,C$ stays inside it. So $v_h\ge-1$ at both isolated corners. They are positive in $z$ and share an endpoint where $z$ vanishes, a contradiction.

**The last mate pair.** Let $E_i\ge c_i$ be the [individual line bound](deficits.md), with $c_i$ of the same parity as $a_i$. The matchings from $A$ already give $\ell_i=\sum_j(2-y_j)$ links. The third matching preserves at most $(3a_i-c_i)/2-\ell_i$ pairs. If this bound is $r-1$, preserving that many would also preserve the last pair. Thus we may reduce the bound by one, giving $E_i\ge c_i+2$.

## 3. Splitting the seven labels into two sets

For any label set $S$, add the vector sums at its members and subtract the corresponding sums on the other side. Cross terms cancel and each internal edge occurs twice. Hence

$$
\sum_{e\subseteq S} v_e=\sum_{e\subseteq S^c}v_e. \tag{2}
$$

Both sums run over edges of $F$. In the table below each entry gives $(d_i,a_i)$. In the lists below it, `ijxy` means $i<j$ and $(t_{ij},t_{ji})=(x,y)$. The programs check the entire labelled lists after the earlier tests. For II the labels 2 and 3 may also be exchanged.

| Case | 0 | 1 | 2 | 3 | 4 | 5 | 6 | Bound |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| I | 02 | 03 | 23 | 26 | 28 | 44 | 44 | $\sum_i E_i\ge8$ |
| II | 02 | 12 | 26 | 26 | 32 | 44 | 44 | $\sum_i E_i\ge6$ |

```text
I   0111 0211 0302 0402 0502 0602 1211 1312 1402 1502 1602 2312 2402 3402
II  0111 0202 0302 0411 0502 0602 1202 1311 1502 1602 2311 2411 3420
```

Take $S=\{2,3,4\}$. In both cases 5 and 6 have neighbours 0 and 1 only, so $v_{05}+v_{15}=v_{06}+v_{16}=0$. Equation (2) gives

$$
v_{23}+v_{24}+v_{34}=v_{01}.
$$

Set $L=w(23,24)$, $R=w(23,34)$ and $T=w(24,34)$. Taking scaled squared norms gives $L+R+T=(6+4+4-4)/2=5$ in I and $L+R+T=(4+4+4-4)/2=4$ in II.

### I. An odd edge count

Using $S=\{3,4\}$ in (2) gives $v_{01}+v_{02}+v_{12}=v_{34}$. All four terms have scaled squared norm four. Hence

$$
w(01,02)+w(01,12)+w(02,12)=4. \tag{3}
$$

At label 0 the two inactive vertices are in pairs 1 and 2. Label the images in $B,C$ by their preimages in $A$. The matching between $B,C$ fixes active symbols. It cannot fix any inactive symbol, which would give a transversal triangle. Thus the two inactive symbols are exchanged, contributing two to the first term. At each of labels 1 and 2 three distinct pairs supply one inactive vertex each. The three symbols must move in a three-cycle, contributing one each to the second and third terms. This accounts for all four edges in (3). In particular, at label 2 there are no mate edges between the images of pairs 0 and 1.

At label 2, pairs 3 and 4 split twice and pairs 0 and 1 split once each. If 0 and 1 split in different matchings then each far fibre has three split labels and one mate edge between 3 and 4. If 0 and 1 split together, there is no edge between them on that side. Equal degrees on all four labels force no edge between 3 and 4 there either. The other side gives a double edge between 3 and 4. Pair 4 is fully active so the matching between the far fibres adds nothing. Thus $L=2$.

At label 3, pair 4 splits twice, 1 and 2 split once each and 0 never splits. Since 4 cannot split alone, each side splits two pairs, giving $R=2$. Thus $T=1$.

At label 4 all four pairs are fully inactive and preserved twice from $A$. If the matching between $B,C$ also preserved all four, all edge counts between groups would be even, contradicting $T=1$. It preserves at most two by the last-pair test. Thus $E_4\ge24-2(8+2)=4$. The [individual bounds](deficits.md) give $E_1,E_2\ge1$ and $E_3\ge2$, for a total of at least eight.

### II. What zero edges force

At label 4 the fully active pair 3 splits twice and mixed pairs 0 and 2 split once each. Each side splits two pairs, giving $T=2$ and $w(04,34)=2$. At label 2 only the mixed pairs 3 and 4 split, once each. They split together, so $L\ge2$. Now $L+R+T=4$ forces $R=0$.

At label 3 the fully inactive pairs $X=0,Y=4$ are preserved twice. The mixed pairs $U=1,V=2$ are preserved once each, say both into $B$. Their images in $B$ have used their one link each. If $E_3=2$, the matching between $B,C$ must give $(18-2)/2-6=2$ links. It must send both $X,Y$ in $B$ to fully inactive pairs in $C$.

Neither $X$ nor $Y$ can map back to its own group. A return to the same source symbol gives a transversal triangle and a return to its mate gives three common neighbours, as in the [four-pair proof](mates.md). The only possible fully inactive pair in $C$ besides $X,Y$ consists of one point each from $U,V$. Sending $Y$ to this pair would give an edge between $Y$ and $V$. Sending $X$ to this pair forces $Y$ to go to $X$, so the two inactive points from $U,V$ in $B$ would go to $Y$ in $C$. Both cases contradict $R=0$.

Thus $X,Y$ must be exchanged. This gives $w(03,34)=4$, so $v_{03}=-v_{34}$. But $[v_{04},v_{34}]=-2$ now yields $[v_{04},v_{03}]=2$, impossible for two edges sharing label 0. This excludes $E_3=2$. The individual bounds give $E_2,E_3\ge2$ and both are even, so they sum to at least six.

## 4. Summation and reproduction

For each of [162 cases](cuts/bound_shapes.txt) enumerate the labelled complements and deficit tables. Apply the [line and vector tests](deficits.md) and [four-pair tests](mates.md). In each remaining table check for the norm-fourteen and three-term contradictions. Take the maximum of the previous bound, the sum after the last-pair test and the bound from Section 3. Minimize over the surviving tables for the same case. A dash denotes an empty minimum.

Add $553191 H_p$ to the left side of the [point inequality](balance.md). By (1) the same global upper bound holds on summation. With the [integer coefficients](cuts/), summing as in [equation (38)](interval.md) gives, for $g$ grids,

$$
Q\cdot 2(n-2079+9g)>9\alpha g+99\beta,\qquad
Q=\eta+6\tau=2404168+6\cdot1265972=10000000,
$$

with $\alpha=20000000$ and $\beta=-156363600$. The terms in $g$ cancel, giving

$$
20000000(n-1305)>3600.
$$

Since $3\mid n$, we get $n\ge1308$. The [six-vertex identities](four.md) give at least $209286+1308=210594$ induced hexagons and at most $(4158-1308)/3=950$ induced triangular prisms. The existence problem remains open.

The [four-line theorem](clique/README.md) and [vertex bound of 11 grids](density/README.md) have separate checks. The argument here works with that vertex bound. Run the following from this directory for the integer part of the proof.

```sh
python3 -B cuts.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --cuts
```

| Check | Python | C++20 |
| --- | ---: | ---: |
| Labelled complements | 1,574 | 1,574 |
| Deficit tables / after line tests / after original vector tests | 24,602 / 3,804 / 2,926 | 24,602 / 3,804 / 2,926 |
| Removed successively by clique, cancellation, split count | 9 / 147 / 1,686 | 9 / 147 / 1,686 |
| Removed successively by norm fourteen and three-term sums | 159 / 4 | 159 / 4 |
| Bounds increased by the last pair and by the cut argument | 208 / 3 | 208 / 3 |
| Point margin | at least 281 | minimum 1,415 |
| Accepted grid templates / total | 3,081 / 3,570 | 3,081 / 3,570 |
| Minimum grid margin | 168 | 168 |

Python uses branch and bound. C++ checks 313,090,480 assignments individually on 421 retained point graph representatives. Both use the same integer coefficients. They verify the finite enumerations and inequalities and check the complete labelled tables in Section 3. The graph arguments remain proofs on paper.
