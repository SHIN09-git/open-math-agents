# Three fibers of a line give at least 1,320 triangle pairs

[中文](fibers.zh.md) · [Index](README.md) · [332 scores](fibers/bound_shapes.txt) · [Python](capacity.py) · [C++20](incidence/capacity.cpp)

**Theorem.** In an $\operatorname{srg}(99,14,1,2)$, the number $n$ of unordered pairs of disjoint triangles joined by exactly two edges satisfies

$$
\boxed{n\ge1320.}
$$

Call triangles *lines* and induced $3\times3$ rook graphs *grids*. Let $d_I$ be the number of grids containing line $I$. A red line, one with $d_I=6$, gives $n\ge1350$ by the [twenty-line argument](red_cube.md). Assume henceforth that there is no red line. Then every line has degree at most four.

The key observation concerns the distribution of mate pairs at the three points of the same line. We can add four units at some points near equality and subtract eight at others. Section 1 proves that the net change is nonpositive. Section 2 improves the count along the joining edges. Sections 3 and 4 give the point inequality and the integer checks.

## 1. When must a pair have just one link?

Fix a line $I$. Its three points each have twelve neighbors off the line, forming three fibers. Each fiber consists of six adjacent pairs, called mate pairs. Two fibers are joined by a perfect matching. A vertex in a triangle meeting all three fibers is active. Each fiber has the same number $a_I$ of inactive vertices. Discard the mate pairs in grids through $I$, leaving $6-d_I$ pairs per fiber.

When a matching sends one mate pair to another, put a link between them. A matching preserves activity. Thus a pair of two inactive vertices can only link to another such pair. Call these pairs *doubles*.

**Lemma.** If exactly one double in some fiber has two links, then some fiber contains a double with just one link.

Suppose there is no double with just one link in any of the three fibers. Each matching gives a bijection on the doubles with two links, since an image has at least one link and so must have two. Hence there is exactly one such double in each fiber, and they are pairwise linked. Now follow the three matchings around the triangle. If both vertices return to themselves, they are active. If they are interchanged, the six vertices form a $K_{3,3}$, giving three common neighbors to two vertices on the same side. Either case is impossible.

Apply the lemma only on lines with $(d_I,a_I)=(2,4)$. For $p\in I$, use the first applicable row below in the fiber at $p$.

| Condition on doubles | $w_I(p)$ |
| --- | ---: |
| Some double has just one link | $-8$ |
| None has just one link and exactly one has two links | $4$ |
| Otherwise | $0$ |

Use zero on all other lines. Whenever one point gets a positive value, at least one of the other two gets $-8$. Put $W_p=\sum_{I\ni p}w_I(p)$. Then

$$
\sum_p W_p=\sum_I\sum_{p\in I}w_I(p)\le0. \tag{1}
$$

## 2. Count singletons of either class

At $p$, the seven lines through it form the vertex set of $D_p$. Two are adjacent if they lie in a common grid. Write $e_p$ for the number of edges and $m_p$ for the number of unordered pairs of disjoint edges of $D_p$. Set $r_I=\min(2,d_I)$.

For each threshold $h=0,1$ partition the lines into $d_I\le h$ and $d_I>h$. Fix an edge $py$ and use the matching on its line from the fiber at $p$ to that at $y$. A mate pair is split when its two images are no longer adjacent. Classify each pair by the line it forms with its base point.

On the $p$ side, count one for $y$ if **either class has exactly one split pair**. Count only once if both do. Sum over the fourteen neighbors and the two thresholds to obtain $S'_p$.

The [cycle argument](bridges.md) applies directly. Contract the mate pairs on both sides and discard the two-edge components. Each remaining cycle has at least two vertices on each side. If a class occurs just once on one side, its cycle contains both classes and has at least two edges across the partition. This pays for at most one count per side. Each line pair counted by $n$ has two joining edges and crosses $|r_T-r_U|$ thresholds. Thus

$$
\sum_p S'_p\le2\sum_{\{T,U\}\text{ counted by }n}|r_T-r_U|.
$$

Use the [selection bound](capacity.md), equation (2), to get

$$
\sum_p\left(8m_p-2\sum_{I\ni p}r_Ia_I+S'_p\right)\le0. \tag{2}
$$

## 3. The point inequality

Label the lines at $p$ by $0,\ldots,6$. On a nonedge $ij$ of $D_p$, let $t_{ij}$ count the vertices of $j$ other than $p$ that are inactive relative to $i$. This also counts the splits of pair $i$ when using $j$ as the base line. Write

$$
\epsilon_{ij}=t_{ij}+t_{ji}-2\ge0,\qquad
D_p^*=\sum_{ij\notin E(D_p)}\epsilon_{ij}
=\sum_{i\ni p}a_i-2(21-e_p).
$$

The sum runs over unordered pairs of distinct labels. Let $E_i$ be the sum of the incident $\epsilon$ over the three points of $i$, and $P_p=\sum_{i\ni p}E_i$. With $g$ the total number of grids, the [excess identities](excess.md) give

$$
\sum_p e_p=9g,\qquad D=\sum_p D_p^*=2(n-2079+9g),\qquad \sum_p P_p=6D.
$$

Let $k_p$ count the lines at $p$ with $(d_i,a_i)=(0,3)$. The [marked-line count](cuts.md) gives $\sum_p H_p\le0$ for $H_p=k_p-3\min(k_p,D_p^*)$.

We check the following inequality.

$$
\boxed{40m_p-10\sum_{i\ni p}r_i a_i+26D_p^*+H_p+K_p\ \ge\ 196e_p-1508},
\qquad K_p=12P_p+5S'_p+W_p. \tag{3}
$$

Sum over all 99 points. By (1), (2) and the marked-line count,

$$
196\cdot9g-99\cdot1508\le(26+6\cdot12)D=196(n-2079+9g).
$$

Thus $196(n-1317)\ge60$. Since $2n=3\sum_I a_I$, we have $3\mid n$ and hence $n\ge1320$. The [six-vertex identities](four.md) give at least $210606$ induced hexagons and at most $946$ induced triangular prisms. The existence question remains open.

## 4. Integer checks

Keep the point graphs, assignment restrictions, deficit tables and four exclusions from [Sections 3 and 4 of the preceding proof](capacity.md). The option `--fibers` changes the scores as follows.

**Initial bound.** Let $c_p$ be the number of $(2,4)$ lines at $p$. If $w_i(p)=-8$, there is some $j$ with $(t_{ij},t_{ji})=(2,1)$. This contributes one unit to $D_p^*$ and cannot supply such an ordered pair at the other end. Hence

$$
K_p\ge12\max\left(\sum_i C_i,2D_p^*\right)+5(L_0+L_1)-8\min(c_p,D_p^*).
$$

Here $C_i$ is the [basic line charge](excess.md), and $L_h$ is the [lower bound on low-degree singletons](bridges.md). Counting either class can only increase that number. On partial assignments the Python dynamic program uses $H_p\ge-2k_p$ and $W_p\ge-8c_p$, restoring the two minima at a complete assignment.

**Local scores.** For each of the [332 rows](fibers/bound_shapes.txt), generate the labeled complements and directed deficits. Keep the earlier lower bound $b$ on $P_p$, also taking $b\ge8$ on `00 14 14 24 36 36 44` by the [second product obstruction](moments.md). For a $(2,4)$ line $i$, use just the terms with $t_{ij}=2$. These have $2-t_{ji}$ links each, so the table determines $W_p$.

For each base line, distribute the splits over the two matchings. In a matching with $q$ splits, of which $z$ have degree at most $h$, count one if $z=1$ **or** $q-z=1$. Still reject $q=1$. Denote the resulting lower bound on $S'_p$ by $s$, or by $s_0$ under the extra separation condition for zero excess. Use the two refinements from the [preceding proof](capacity.md). Add $W_p$ to the applicable bound below.

| Case | Lower bound on $12P_p+5S'_p$ |
| --- | ---: |
| Usual | $12b+5s$ |
| $b=0$ | $\min(5s_0,24+5s)$ |
| Special table with $b=6$ in `02 02 24 26 26 44 44` | $\min(12\cdot6+5\cdot8,12\cdot8+5\cdot4)$ |

Drop the zero-excess branch when it is infeasible. Minimize over the feasible tables for each row. Use a dash for an empty minimum. Combine the result with the initial bound by taking the maximum.

**Where four units matter.** Take `00 24 25 25 44 44 44`. The digits of each word give $i,j,t_{ij},t_{ji}$ in that order.

```text
0102 0202 0302 0402 0502 0602 1212 1312 1402 2311 2502 3602
```

Here $e_p=9$, $m_p=15$, $D_p^*=2$ and $\sum r_i a_i=52$. Equation (3) requires $K_p\ge124$. The individual line bounds sum to ten and $s=0$, giving $120$ so far. The sole double on line 1 comes from line 0 and has both links. Thus $W_p=4$, exactly what is needed.

**Reproduction.** Check the [four-line theorem](clique/README.md) separately. From this directory run

```sh
python3 -B capacity.py --fibers
cd incidence
g++ -O3 -std=c++20 capacity.cpp -o capacity
./capacity --fibers
```

| Check | Count |
| --- | ---: |
| Rows / impossible / numerical | 332 / 144 / 188 |
| Labeled complements / deficit tables | 2,851 / 41,668 |
| After line tests / vector tests | 8,510 / 6,762 |
| Removed by clique, cancellation and split counts | 63 / 290 / 3,358 |
| Removed by norm fourteen and triple sum | 504 / 6 |
| Improved by last pair and cut identity | 631 / 2 |
| Improved by separation at zero and by four mixed pairs | 3 / 1 |
| Tables with positive / negative $W_p$ | 2,008 / 172 |
| Point graph representatives / minimum margin bound | 454 / 0 |

Both programs check the integer table and (3) independently. C++ checks 313,911,511 assignments passing the preliminary restrictions. It looks up 2,196 assignments with nonpositive initial margin. The final 217 equalities concern only the local checks.
