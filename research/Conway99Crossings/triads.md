# Unselected pairs from three lines and a bound of 1,326

[中文](triads.zh.md) · [Index](README.md) · [Later bound of 1,338](joint.md) · [838 scores](triads/bound_shapes.txt) · [Local check](triads/local.py) · [Python](triads.py) · [C++20](incidence/capacity.cpp) · [Scoring](incidence/triads.hpp)

**Theorem.** In an $\operatorname{srg}(99,14,1,2)$, let $n$ count unordered pairs of disjoint triangles joined by exactly two edges. Then

$$
\boxed{n\ge1326.}
$$

The [six-vertex identities](four.md) give at least $210612$ induced hexagons and at most $944$ induced triangular prisms. Existence remains open.

Call a triangle a line and an induced $3\times3$ rook graph a grid. Write $g$ for the number of grids and $d_T$ for the number containing line $T$. A red line ($d_T=6$) already gives $n\ge1350$ by the [twenty-line count](red_cube.md). Assume henceforth there is no red line, so each degree is at most four. We need no prior bound on $g$.

We make three changes to the [proof of 1,323](repeats.md). We reserve a unit in the cycle count to pay for unselected pairs forced by triples of lines. We compare cells of the same grid using lines that cannot be selected. Finally we use five small vector arguments to improve the bounds for specific deficit tables.

## 1. Notation and previous estimates

Label the seven lines through $p$ by $0,\ldots,6$. In the point graph $D_p$ join two lines when they lie in a common grid. Write $F=F_p$ for its complement, $e_p$ for its number of grid edges (that is, $|E(D_p)|$), and $m_p$ for the number of disjoint pairs of grid edges. Thus

$$
m_p=\binom{e_p}2-\sum_{i\ni p}\binom{d_i}2.
$$

The twelve external neighbors of each of the three points of a line $i$ form its three fibers. Adjacent points in the same fiber are mates. The edges between any two fibers form a perfect matching. The $a_i$ points in each fiber outside triangles meeting all three fibers are called inactive. A matching preserves a mate pair if its images are mates, giving a link. Otherwise it splits the pair. Removing the grids containing $i$ leaves $6-d_i$ pairs in each fiber.

For $ij\in E(F)$ let $t_{ij}$ count the endpoints of $j$ other than $p$ that are inactive relative to $i$. With base line $i$, the two matchings out of the fiber at $p$ split pair $j$ a total of $t_{ji}$ times. By the [basic count](README.md) and the [line excess](excess.md), put

$$
\begin{aligned}
\epsilon_{ij}&=t_{ij}+t_{ji}-2\ge0, &
\Delta_p&=\sum_{ij\in E(F)}\epsilon_{ij}=\sum_{i\ni p}(d_i+a_i)-42,\\
E_i&=\sum_{p\in i}\sum_{j\in N_{F_p}(i)}\epsilon_{ij}=3a_i-2f_i,&
P_p&=\sum_{i\ni p}E_i.
\end{aligned}
$$

Here $f_i$ counts all links outside the grids in the three matchings. The previous notes use $D_p^*$ for $\Delta_p$. We have

$$
\sum_p e_p=9g,\qquad D=\sum_p\Delta_p=2(n-2079+9g),\qquad
\sum_pP_p=6D,\qquad 2n=3\sum_T a_T. \tag{1}
$$

**Crossings and losses.** Each disjoint edge pair of $D_p$ gives two grids meeting just at $p$. For each such crossing [select two pairs](README.md) counted by $n$. Each grid contributes the two rows avoiding $p$ or the two columns avoiding $p$. The point of a line unused by the two joining edges is its tip. For each $p\in T$ there are exactly $a_T$ pairs with tip $p$ on side $T$.

Let $r_T=\min(d_T,2)$. A pair $\{T,U\}$ is selected $c\le\min(r_T,r_U)$ times. The loss on side $T$ is $r_T-c$. Distinguish lines with $d_T=2$ and $a_T>4$, with indicator $\chi_T$. Let $L$ count all losses and $L_*$ the losses on distinguished sides. Write

$$
\begin{aligned}
U_p&=\sum_{i\ni p,\ d_i=2}(a_i-4)_+,\\
Q_p&=\#\{ij\in E(F):t_{ij}=t_{ji}=2,\ |N_{D_p}(i)\cap N_{D_p}(j)|\ge2\}.
\end{aligned}
$$

By the [repeated-tip estimate](repeats.md),

$$
L=\sum_p\left(\sum_{i\ni p}r_i a_i-4m_p\right),\qquad
L_*\ge\sum_p(U_p-2Q_p),\qquad \Delta_p\ge2Q_p. \tag{2}
$$

## 2. Reserving a unit for an unselected pair

For each threshold $h=0,1$ call lines of degree at most $h$ low and the rest high. Distinguished lines are always high.

Fix a joining edge $py$. Use the line on this edge as base. Contract the mate pairs in the fibers at $p,y$ and discard double-edge components. The [cycle count](bridges.md) leaves even cycles, each with at least two vertices on either side. Each vertex is a split pair labelled by the line through it and its base point. Each cycle edge corresponds to a pair counted by $n$ with joining edge $py$.

On each side count only the pairs split in this matching.

* Score four if exactly one label is low or exactly one is high. If both conditions hold, score four just once.
* Add $3+h$ if exactly one is low and no split label on this side is distinguished.

Let $S_p$ be the score on the $p$ side summed over the fourteen neighbors and both thresholds. Give each cycle edge between classes weight four if its high end is distinguished and $7+h$ otherwise. Other edges have weight zero.

**The edge weights pay for both scores.** If neither side takes the bonus, any score implies that some cycle is mixed and has at least two transitions worth at least four each. If the $p$ side takes a bonus and there is a low vertex on the $y$ side, one of its two distinct neighbors must be ordinary high. This edge pays $7+h$. If the $y$ side scores just four there is another transition in this cycle. If it too takes the bonus, reversal gives a distinct edge since the two low ends are on different sides. Finally, if there is no low vertex on the $y$ side, that side scores zero and the two edges from the unique low vertex at $p$ pay at least eight.

**Triples.** Set $J_p=0$ if $P_p>0$. When $P_p=0$ choose one triangle in $F$ with all three $a_i=2$, maximizing the number $J_p$ of positive degrees among its labels. Use zero if none exists. Since $E_i=0$, the [line bound](excess.md) excludes $d_i=4,a_i=2$. The three lines are therefore small in the sense of that proof.

By the three-line argument in [Section 2 of the excess proof](excess.md), each chosen line has an unselected pair with tip $p$ on that side. Indeed the inactive endpoints for the three pairs of lines specify three mutually adjacent corners. Pair their line with any of the three lines. The two common neighbors of the tips are on the other two lines, so a selection would put two of the three in a common grid. Charge one unit to the indicated side for each positive degree in the chosen triple. We choose only one triple per point, and the pair and side determine the tip. No side is charged twice. Each charged side is ordinary.

**Combining the counts.** For a pair counted by $n$ let $j$ count its charged sides and let $b_h$ be its edge weight at threshold $h$. Then

$$
b_0+b_1+j\le(8-4\chi_T)(r_T-c)+(8-4\chi_U)(r_U-c). \tag{3}
$$

Assume $r_T\ge r_U$. For $c>0$ there are no charges, and each of the $r_T-r_U$ thresholds crossed costs at most $8-4\chi_T$. For $c=0,r_U=0$ only an ordinary positive side $T$ can be charged. In this case threshold zero costs seven, saving one unit. For $c=0,r_U>0$ the second term on the right is at least four, covering $j\le2$.

Each pair occurs along two joining edges. Doubling (3) and using (2) gives

$$
\begin{aligned}
\sum_p(S_p+2J_p)&\le16L-8L_*,\\
\sum_p\left(64m_p-16\sum_{i\ni p}r_i a_i+8U_p+S_p+2J_p-16Q_p\right)&\le0.
\end{aligned}\tag{4}
$$

## 3. A correction within each grid

A transversal line ($a_i=0$) occurs in no pair counted by $n$. For each edge $ij$ of $D_p$ let $k=e_p+1-d_i-d_j$ count the other grids crossing its grid at $p$. Sum the following scores over the edges to obtain $Z_p$.

| Condition | Score |
| --- | ---: |
| $k=0$, at least one transversal | $-2$ |
| $k=0$, neither transversal | $-1$ |
| $k>0$, both transversal | $4$ |
| Otherwise | $0$ |

Then $\sum_p Z_p\le0$. If there is a transversal row avoiding the cell and also a transversal column avoiding it, we must have $k=0$. Either choice at a crossing would select a transversal.

Let the grid have $a$ transversal rows and $b$ transversal columns. If either number vanishes there is no positive contribution. If both are at least two then all nine cells have $k=0$. If $a=b=1$ the only possible positive contribution is four, and the four cells off both lines each cost at least one. For $a\ge2,b=1$ all six cells off the transversal column have $k=0$, scoring $-6-2a$ in total, while the column scores at most $4a$ and $a\le3$. Interchange rows and columns for the remaining case.

Also use the [three-fiber correction](fibers.md) $W_p$. Only lines $(d_i,a_i)=(2,4)$ contribute. In the fiber at $p$ consider pairs with both points inactive. Score $-8$ if one has exactly one link. Otherwise score four if exactly one has two links and zero in all remaining cases. Summing over these lines gives $W_p$, with $\sum_pW_p\le0$.

## 4. Point inequality and summation

Sections 5 and 6 verify

$$
\begin{aligned}
K_p&=20P_p+S_p+2J_p+\tfrac{11}4W_p+8(\Delta_p-2Q_p)+Z_p,\\
64m_p-16\sum_{i\ni p}r_i a_i+8U_p+30\Delta_p+K_p&\ge316e_p-2413.
\end{aligned}\tag{5}
$$

$W_p$ is a multiple of four. Summing (5) using (1), (4) and the two corrections gives

$$
316\cdot9g-99\cdot2413\le(30+8+6\cdot20)D=316(n-2079+9g).
$$

Cancelling the grid terms gives $316(n-1323)\ge9$. Since $3\mid n$ by (1), this proves $n\ge1326$.

## 5. Five tables checked by hand

Two digits give $(d_i,a_i)$. A word `ijxy` means $ij\in E(F)$ and $(t_{ij},t_{ji})=(x,y)$. All unlisted pairs are edges of $D_p$. Only labels with identical two-digit codes can be permuted.

| Table | Labels in order 0 to 6 | Conclusion |
| --- | --- | --- |
| A | `02 02 24 26 28 44 44` | $P_p\ge8$ |
| B | `02 02 26 26 26 44 44` | Impossible |
| C | `02 22 24 26 44 44 44` | $P_p\ge8$ |
| D | `03 12 23 28 32 44 44` | $P_p\ge4$ |
| E | `03 12 24 28 32 44 44` | $P_p\ge5$ |

```text
A   0111 0211 0302 0402 0502 0602 1211 1302 1402 1502 1602 2322 2402 3402
B   0111 0202 0302 0411 0502 0602 1202 1302 1411 1502 1602 2322 2402 3402
C   0111 0211 0302 0402 0502 0602 1211 1302 1402 2322 2502 3602
D   0111 0211 0302 0411 0502 0602 1211 1302 1502 1602 2302 2411 3420
E   0111 0212 0302 0411 0502 0602 1211 1302 1502 1602 2302 2411 3420
```

**Identities.** For $ij\in E(F)$ take one endpoint other than $p$ on each line and find their common neighbor other than $p$. The four choices give the corner group $X_{ij}$. Let $b_{ij}$ indicate the union of the lines and this group, $M$ be the adjacency matrix, and $\mathbf J$ the all-ones matrix. Use the [cut identity](cuts.md)

$$
v_e=(3I-M+\mathbf J/9)b_e,\qquad [u,v]=u^\top v/7,\qquad
\sum_{e\ni i} v_e=0,\qquad \sum_{e\subseteq H}v_e=\sum_{e\subseteq H^c}v_e. \tag{6}
$$

The last equality holds for every set $H$ of labels. All sums use only edges of $F$. Below, squared norms mean $[v,v]$. When $e,f$ share one label, $w(e,f)=-[v_e,v_f]$ counts edges between their corner groups. The squared norm of $v_{ij}$ is $2(t_{ij}+t_{ji})$ less twice the number of diagonals in $X_{ij}$. Only type $(2,2)$ admits any diagonal. All squared norms are at least four.

With base $i$ name each point in the two far fibers by its preimage in the fiber at $p$. The third matching between far fibers permutes the names, fixing precisely the active names. The four images of pair $j$ make up $X_{ij}$. The edges counted by $w(ij,ik)$ are mate edges within the far fibers and edges of the third matching. If just two pairs split in a matching their images have two mate edges between them. If three split there is one such edge between each two groups.

### Tables A and C

Let $h=4$ in A and $6$ in C. At base 3 both 0 and 1 are preserved twice, while 2 and $h$ are split twice. Hence $w(23,3h)\ge4$. Edge 23 contributes two units of excess, so $E_3\ge2$ and is even.

If $E_3=2$, then $f_3=(18-2)/2=8$. The two outgoing matchings supply four links, so the third must preserve all four pairs. Both names of $h$ are active and each has its images matched to one another. In both far fibers their mates are the images of 2. The third matching therefore sends the two inactive names of 2 to their own set, so swaps them. This gives both diagonals in $X_{23}$. The squared norms of $v_{23},v_{3h}$ are now both four. Since $w(23,3h)\ge4$, we have $v_{23}=-v_{3h}$.

At base 2 the same diagonals swap the two inactive names of 3. The other two inactive names, from 0 and 1, must swap, so $w(02,12)\ge2$. At each of bases 0 and 1 there are just two inactive names in different pairs, so $w(01,02),w(01,12)\ge2$.

Take $H=\{0,1,2\}$ in (6). The sum on its complement is $v_{23}+v_{24}+v_{34}=v_{24}$ in A and $v_{36}$ in C. Its squared norm is four. Each term on the left also has squared norm four. Thus the three values of $w$ sum to four, contradicting the lower bound of six. So $E_3\ge4$.

Similarly $E_2\ge2$ and is even. Equality gives $f_2=(12-2)/2=5$. Only two links come from the outgoing matchings, forcing the third matching to preserve exactly three of four pairs. The last pair would be preserved as well. Thus $E_2\ge4$, giving eight in total.

### Table B

Take $H=\{0,1,4\}$ in (6). Only edge 23 lies in the complement. Swaps of inactive names at bases 0 and 1 give $w(01,04),w(01,14)\ge2$. At base 4 only pairs 0 and 1 split, once each. They must split together, so $w(04,14)\ge2$. The left side has squared norm at most $12-2\cdot6=0$ and the right side at least four.

### Tables D and E

Write $\gamma=t_{20}$, equal to one in D and two in E. The squared norm of $v_{02}$ is $2+2\gamma$ and all others are four. For $H=\{0,1,2\}$ the complement in (6) contains only edge 34. Hence

$$
w(01,02)+w(01,12)+w(02,12)=3+\gamma.
$$

The first term is at least one since the three inactive names at base 0 come from 1, 2 and 4 and form a three-cycle. The second is at least two by the swap at base 1. At base 2 we have $w(02,12),w(02,24)\ge\gamma$. For $\gamma=1$ this is another three-cycle. For $\gamma=2$ the two inactive names of 0 cannot map to one another because $X_{02}$ has a row or column edge and so no diagonal. They must map to the two inactive names from 1 and 4 and vice versa. Thus the three terms in the equation are exactly $1,2,\gamma$.

Now take $H=\{0,2,4\}$. The sum on the complement is $v_{13}+v_{15}+v_{16}=-v_{01}-v_{12}$, of squared norm four. The three terms at 4, on 04, 24 and 34, have equal squared norms and sum to zero, so their pairwise $w$ values are two. Since $w(02,04)\ge1$, the same calculation gives $w(02,24)=\gamma$.

Thus at base 2 no mate edges in the far fibers join the images of 0 to those of 1 or 4. Pairs 0, 1 and 4 each split once, and 3 splits twice. As a single split is impossible the two split sets have sizes two and three. They must be $\{0,3\}$ and $\{1,3,4\}$. Both names of 3 are active, giving $w(23,24)=1$.

Take $H=\{2,3,4\}$. The two terms at each of 5 and 6 cancel, leaving $v_{01}$ on the complement. Since $w(24,34)=2$, taking squared norms gives $w(23,34)=1$. At base 3 both outgoing matchings preserve all four pairs. If $E_3=0$ the third matching must also preserve all four, making every edge count between two groups even. Thus $E_3\ge2$. Also $E_0\ge1$ and by parity and the excess on 02, $E_2\ge\gamma$. The sum is at least $3+\gamma$.

## 6. Integer verification

**Preliminary bound.** Use the [four-line theorem](clique/README.md), the [point and assignment conditions](capacity.md) and the [line bound](excess.md) $C_i$. Let $L_h$ be the [lower bound on low singletons](bridges.md), $c_{24}$ the number of $(2,4)$ lines through $p$, and $z$ the number of edges of $D_p$ with $k=0$. Each negative fiber correction needs a distinct $(2,1)$ entry costing one unit of excess. Thus

$$
K_p\ge20\max\left(\sum_iC_i,2\Delta_p\right)
+(4+3\mathbf1_{\{U_p=0\}})(L_0+L_1)-22\min(c_{24},\Delta_p)-2z. \tag{7}
$$

**Detailed check.** Keep the [four previous exclusions](capacity.md). Reconstruct every labelled complement and every full deficit table for each of the [838 rows](triads/bound_shapes.txt). Apply the line, vector, mate, cut and product tests used in the [three-fiber proof](fibers.md). Then use the five tables of Section 5 and the three directed product tests below. Let $b$ be the resulting lower bound on $P_p$.

For each base $i$ enumerate the two outgoing matchings at the level of split sets. Label $j$ must split $t_{ji}$ times and a single split is impossible. Minimize the score of Section 2 for each base and sum to get $s$. When $P_p=0$, if $a_i=2$ and there are two $(1,1)$ entries, these must split in different matchings by [zero-excess separation](capacity.md). Call the resulting bound $s_0$. Only the zero branch uses $J_p$, computed as in Section 2.

| Case | Lower bound for $20P_p+S_p+2J_p$ |
| --- | ---: |
| General | $20b+s$ |
| $b=0$ | $\min(s_0+2J_p,40+s)$ |
| Special table with $b=6$ in `02 02 24 26 26 44 44` | $\min(120+32,160+s)$ |

In the second row all $E_i$ are even. The third row has $s=16$. If $P_p=6$, the [four mixed pairs argument](capacity.md) forces at least eight basic scores worth at least four each. Omit impossible branches, add $\tfrac{11}4 W_p+8(\Delta_p-2Q_p)+Z_p$, then take the minimum over the tables of a row. A dash denotes no remaining table. Finally take the maximum with (7).

**Directed products.** For `10 14 24 36 36 40 44` six tables reach this stage. Write `ij` for $t_{ij}=2,t_{ji}=0$. Up to swapping 3 and 4 these are the following three orientations. Index the arrows from zero in the stated order. At corner $x$ write $r_i=v_i(x)$ with $i$ now indexing arrows. A triple $(i,j,c)$ denotes $c(r_i-7\mathbf1_{\{x\in X_i\}})r_j$. By the [corner product identity](oriented.md) each term sums to zero over all 84 corners.

```text
I    10 20 30 40 60 21 31 41 15 32 62 45
     (3,3,1) (7,3,1)
II   10 20 30 40 60 12 31 41 61 32 25 45
     (2,2,1) (6,2,1)
III  10 20 30 40 60 21 31 15 61 32 42 45
     (0,0,-1) (0,1,1) (0,9,-1) (2,0,1) (4,0,1)
     (7,9,1) (9,0,-1) (10,0,1) (11,9,-1)
```

Enumerating the admissible single rows for each of the 21 groups gives 83, 81 and 80 rows in total, respectively. The sums of the group minima are $2,2,1$. Each group has four corners, so all three totals must be positive, a contradiction.

**Reproduction.** Check the [four-line theorem](clique/README.md) separately. Then run from this directory

```sh
python3 -B triads/local.py
python3 -B triads.py
cd incidence
g++ -O3 -std=c++20 capacity.cpp -o capacity
./capacity --triads
```

| Check | Count |
| --- | ---: |
| Rows / excluded / numerical | 838 / 345 / 493 |
| Labelled complements / tables | 8,496 / 394,288 |
| After line / vector tests | 68,373 / 59,318 |
| Removed successively by clique, cancellation and split tests | 841 / 1,305 / 31,185 |
| Removed by squared norm fourteen and the three-term test | 5,509 / 50 |
| Matches in Section 5 / additional directed exclusions | 12 / 6 |
| Point representatives / minimum margin bound | 454 / 0 |

Python uses dynamic programming to bound partial assignments. C++ independently visits 313,911,511 assignments satisfying the preliminary constraints, making 6,140 lookups at nonpositive preliminary margin. The 28 final equalities only indicate local feasibility. Both programs check the complete table matches and the integer inequalities. The deductions in Section 5 are by hand.

The standalone [local check](triads/local.py) tests 19 combinations of line types and multiplicities, 8,176 allowed patterns of transversals and crossings, and 4,515,588 cycle labelings including the choice of threshold.
