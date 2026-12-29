# Repeated tips and split mate pairs give a lower bound of 1,323

[中文](repeats.zh.md) · [Index](README.md) · [419 scores](repeats/bound_shapes.txt) · [Cycle check](repeats/cycles.py) · [Python](capacity.py) · [C++20](incidence/capacity.cpp)

**Theorem.** In an $\operatorname{srg}(99,14,1,2)$, the number $n$ of unordered pairs of disjoint triangles joined by exactly two edges satisfies

$$
\boxed{n\ge1323.}
$$

Call triangles lines and induced $3\times3$ rook graphs grids. Write $d_T$ for the number of grids through line $T$. A red line with $d_T=6$ gives $n\ge1350$ by the [twenty-line count](red_cube.md). Assume henceforth there are no red lines. Then $d_T\le4$.

We use two restrictions. One comes from the [four possible opposite tips for degree two](double_hits.md), the other from the [cycles formed by split mate pairs](fibers.md). Both can count the same loss. Section 2 proves a joint bound.

## 1. Each repetition uses a diagonal edge

The vertices of $D_p$ are the seven lines through $p$, adjacent when they share a grid. Let $e_p$ count its edges and $m_p$ its unordered pairs of disjoint edges. Each such pair gives a crossing of grids. Choose two pairs counted by $n$ at each crossing as in the [crossing count](README.md). Let $c(T,U)$ count the selections of the pair $T,U$. With $r_T=\min(d_T,2)$,

$$
c(T,U)\le\min(r_T,r_U).
$$

On each side of a pair, the point missed by the joining edges is the tip. The twelve neighbors off $T$ of each of its three points form a fiber. Each fiber has $a_T$ inactive vertices, those outside the triangles meeting all three fibers. For each $p\in T$, exactly $a_T$ pairs have tip $p$ on side $T$.

Define the loss on side $T$ of a pair to be $r_T-c(T,U)$. Write $L$ for the sum of both sides' losses over all pairs. Call a line *distinguished* when $d_T=2$ and $a_T>4$. Let $L_*$ be the sum restricted to distinguished sides. Each crossing contributes four line occurrences, so

$$
L=\sum_p\left(\sum_{T\ni p}r_Ta_T-4m_p\right).
$$

Fix a distinguished $T$ and tip $p$. In a twice-selected pair, the two crossing centers lie one on each of the two neighbors of $T$ in $D_p$. Each neighbor offers two possible centers. The common neighbor of the two centers other than $p$ is the opposite tip $q$. Thus $q$ has at most four possible positions. Each position gives at most two such pairs, since a point of $T\setminus\{p\}$ has just two common neighbors with $q$. Count one repetition if two pairs do occur at the same position, and denote the repetition count by $b(T,p)$. At most $4+b(T,p)$ pairs were selected twice. Each remaining pair loses at least one unit on this side. The loss here is at least

$$
a_T-4-b(T,p).
$$

**At the opposite tip.** By [Section 2 of the repeated-tip argument](double_hits.md), if lines $i,j$ at $q$ give this repetition, they are nonadjacent in $D_q$ and have at least two common neighbors there. Choose a point other than $q$ from each of $i,j$. Their common neighbor other than $q$ runs over a $2\times2$ array of corners. The two nontips of $T$ form a diagonal edge of this array. A diagonal edge uniquely determines $T$ and $p$.

On a nonedge $ij$ of a point graph, let $t_{ij}$ count the two nonbase points of $j$ that are inactive relative to $i$. By the [nine-point patch argument](patch.md), a diagonal edge precludes every row and column edge. Hence $(t_{ij},t_{ji})=(2,2)$. Define

$$
\begin{aligned}
Q_p&=\#\{ij\notin E(D_p):t_{ij}=t_{ji}=2,
          |N_{D_p}(i)\cap N_{D_p}(j)|\ge2\},\\
U_p&=\sum_{T\ni p,\ d_T=2}\max(0,a_T-4).
\end{aligned}
$$

Nonedges are unordered pairs of distinct labels. There are at most two diagonal edges per array. We have proved

$$
\boxed{L_*\ge\sum_p(U_p-2Q_p).} \tag{1}
$$

Put $D_p^*=\sum_{ij\notin E(D_p)}(t_{ij}+t_{ji}-2)$. Each summand is nonnegative and equals two on each pair counted by $Q_p$, so $D_p^*-2Q_p\ge0$.

## 2. Allocating the loss

For each threshold $h=0,1$, call a line low if $d_T\le h$ and high otherwise. Distinguished lines are always high. For a pair, label the sides so $r_T\ge r_U$ and write $\chi_T$ for the indicator of a distinguished side. Assign a cost of $2-\chi_T$ to each threshold separating the two sides. There are $r_T-r_U$ such thresholds, and $c=c(T,U)\le r_U$. Thus

$$
(2-\chi_T)(r_T-r_U)
\le (2-\chi_T)(r_T-c)+(2-\chi_U)(r_U-c).
$$

Each pair appears along both joining edges. If our count along each joining edge and for each threshold is bounded by the total cost of edges across the partition, its grand total will be at most $4L-2L_*$.

Fix a joining edge $py$ and use the line containing it as the base line. In the fibers at $p,y$, the adjacent pairs are called mate pairs. The two fibers are joined by a perfect matching. Contract the mate pairs and discard the components of two parallel edges. The remaining cycles have length at least four. Each vertex is a split pair, labeled by the line it forms with its base point. Each edge represents a pair counted by $n$ with joining edge $py$. See the [even-cycle count](bridges.md).

Count one on the $p$ side for each of the following conditions that holds.

1. Exactly one split pair is low or exactly one split pair is high. Count just once under this rule if both hold.
2. Exactly one split pair is low and there are no distinguished lines through $p$, that is, $U_p=0$.

Do the same at $y$. The cost of the crossing edges of the partition covers the sum on the two sides.

* If both sides use only the first rule, any nonzero count gives a cycle containing both classes. At least two edges cross the partition, each of cost at least one.
* Suppose $p$ uses the second rule and there is a low vertex on the $y$ side. Its two neighbors are distinct, so at least one is high on the $p$ side. This edge costs two. If $y$ also uses the second rule, reversing the argument gives a distinct edge of cost two. If $y$ uses only the first, the same cycle has at least one more edge across the partition, costing at least one.
* If $p$ uses the second rule and the $y$ side has no low vertices, $y$ scores zero because it has at least two vertices. Both edges from the unique low vertex at $p$ cross the partition, covering the two units.

For example, in a four-cycle with one low and one high vertex per side, let just the high vertex at $y$ be distinguished. The crossing edges cost three in total. Applying rule 2 on both sides would overcount. An [optional check](repeats/cycles.py) covers 2,257,794 labelings with at most six pairs per side, even allowing rule 2 whenever none of the split pairs on that side is distinguished.

Let $S''_p$ be the count on the $p$ side summed over the fourteen neighbors and the two thresholds. By the count above and (1),

$$
\sum_p S''_p\le4L-2L_*,\qquad
\sum_p\left(16m_p-4\sum_{T\ni p}r_Ta_T+S''_p+2U_p-4Q_p\right)\le0. \tag{2}
$$

## 3. Summation

Keep the notation of the [three-fiber argument](fibers.md). Let $P_p$ be the sum of the total excesses $E_T$ of the seven lines through $p$. Set $H_p=k_p-3\min(k_p,D_p^*)$, where $k_p$ counts the $(d_T,a_T)=(0,3)$ lines through $p$. Let $W_p$ be the correction summed over $(2,4)$ lines. Give $-8$ when some pair of two inactive vertices has just one link, four when no such pair has just one link and exactly one has two links, and zero otherwise. Let $g$ denote the total number of grids. Then

$$
\sum_p H_p\le0,\quad \sum_p W_p\le0,\quad
\sum_p e_p=9g,\quad D=\sum_p D_p^*=2(n-2079+9g),\quad \sum_p P_p=6D.
$$

We verify the following inequality.

$$
\begin{aligned}
K_p&=19P_p+4S''_p+W_p+8(D_p^*-2Q_p),\\
64m_p-16\sum_{T\ni p}r_Ta_T+8U_p+33D_p^*+6H_p+K_p&\ge310e_p-2376.
\end{aligned}\tag{3}
$$

Sum over 99 points and use four times (2). This gives

$$
310\cdot9g-99\cdot2376\le(33+8+6\cdot19)D=310(n-2079+9g).
$$

Hence $310(n-1320)\ge66$. Since $2n=3\sum_T a_T$, we have $3\mid n$ and therefore $n\ge1323$. The [six-vertex identities](four.md) imply at least $210609$ induced hexagons and at most $945$ induced triangular prisms. The existence question remains open.

## 4. Checking (3)

Use the restrictions from the [three-fiber proof](fibers.md) and the [four exclusions](capacity.md). Let $C_i$ be the individual line bounds, $L_0,L_1$ the lower bounds on low singletons, and $c_p$ the number of $(2,4)$ lines at $p$. Since $D_p^*\ge2Q_p$, we initially take

$$
K_p\ge19\max\left(\sum_i C_i,2D_p^*\right)
+4(1+\mathbf1_{\{U_p=0\}})(L_0+L_1)-8\min(c_p,D_p^*).
$$

For each of the [419 rows](repeats/bound_shapes.txt), reconstruct the labeled complements and the tables of directed deficits. Each table determines $Q_p$ and $W_p$. Use the two rules in Section 2 to enumerate the distributions of splits over the two matchings for each base line. Call the resulting lower bound $s$, or $s_0$ if we impose the separation condition for $P_p=0$. Let $b$ be the previous lower bound on $P_p$. Add $W_p+8(D_p^*-2Q_p)$ to the applicable score below, then minimize over feasible tables.

| Case | Lower bound on $19P_p+4S''_p$ |
| --- | ---: |
| Usual | $19b+4s$ |
| $b=0$ | $\min(4s_0,38+4s)$ |
| Special table with $b=6$ in `02 02 24 26 26 44 44` | $\min(19\cdot6+4\cdot8,19\cdot8+4\cdot4)$ |

The special table has $U_p>0$, so the [four mixed pairs argument](capacity.md) applies unchanged. Discard an infeasible branch and write a dash for an empty minimum. For each assignment, take the maximum of the verified score and the initial bound.

**Example.** Use `00 24 24 26 44 44 44`, with each four-digit word giving $i,j,t_{ij},t_{ji}$.

```text
0102 0202 0302 0402 0502 0602 1202 1322 1402 2302 2502 3602
```

Here $D_p^*=2$, and only 13 has deficits $(2,2)$. In the point graph, 1 has neighbors 5 and 6, while 3 has neighbors 4 and 5. The sole common neighbor is 5, so $Q_p=0$. Also $e_p=9$, $m_p=15$, $\sum r_i a_i=52$, $U_p=2$ and $H_p=0$. Equation (3) needs $K_p\ge204$. We have $b=10$, $s=0$, $W_p=4$. Adding $8(2-0)$ gives $210$. Ignoring the common-neighbor count would give just $194$.

Verify the [four-line theorem](clique/README.md) separately. Then run the following from this directory.

```sh
python3 -B repeats/cycles.py
python3 -B capacity.py --repeats
cd incidence
g++ -O3 -std=c++20 capacity.cpp -o capacity
./capacity --repeats
```

| Check | Count |
| --- | ---: |
| Rows / impossible / numerical | 419 / 186 / 233 |
| Labeled complements / deficit tables | 3,295 / 77,021 |
| After line tests / vector tests | 16,187 / 13,839 |
| Removed by clique, cancellation and split counts | 85 / 372 / 7,529 |
| Removed by norm fourteen and triple sum | 990 / 8 |
| Improved by last pair and cut identity | 1,183 / 3 |
| Improved by separation at zero and by four mixed pairs | 2 / 1 |
| Tables with positive / negative $W_p$ | 3,322 / 744 |
| Tables with $D_p^*>2Q_p$ | 3,690 |
| Point graph representatives / minimum margin bound | 454 / 0 |

Python uses dynamic programming to bound partial assignments. C++ goes through all 313,911,511 assignments satisfying the preliminary restrictions. It looks up 2,796 assignments with nonpositive initial margin. The final 193 equalities concern only the local checks.
