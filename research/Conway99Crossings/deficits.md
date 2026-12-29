# Enumerating deficits at a point gives the bound 1,281

[中文证明](deficits.zh.md) · [Python](deficits.py) · [C++20](incidence/deficits.hpp) · [26 local rows](deficits/bound_shapes.txt) · [Integer certificate](deficits/)

Let $n$ count unordered pairs of disjoint triangles joined by exactly two edges in a putative $\operatorname{srg}(99,14,1,2)$, and let $g$ count induced $3\times3$ rook grids. Then

$$
\boxed{n\ge1281.}
$$

We use the local reductions of the [corner product bound](products.md). We now test 26 more lists of seven lines by enumerating all labeled graphs and directed deficits for each list, with the same tests throughout.

## 1. Reading the local table

At $p$ the seven lines form a graph $D_p$, adjacent when in a common grid. Write $(d_i,a_i)$ for a line's grid degree and number of inactive vertices per fiber. Write $t_{ij}$ for its deficit against $j$. See the [crossing count](README.md) and [line excess](excess.md) for the definitions.

Each row of the [table](deficits/bound_shapes.txt) starts with the seven pairs in lexicographic order. For example `24` denotes $(2,4)$. All inactive counts in this table are single digits. A trailing dash indicates that the assignment is impossible. Otherwise the last entry is the minimum computed lower bound over the surviving deficit tables, applied to

$$
\sum_{i\ni p}E_i,\qquad E_i=\sum_{q\in i}\ \sum_{ij\ \text{a nonedge of }D_q}\epsilon_{ij}(q).
$$

Thus each $E_i$ counts excess at all three points of line $i$. A retained deficit table need not be realizable in a 99-vertex graph.

For example, `10 14 24 24 28 44 60 10` gives a lower bound of ten. Use the labels $O,T,A,B,C,P,Q$ in this order. The universal vertex $Q$ uses up the degrees of $O,T$. Thus $P$ meets $A,B,C,Q$ and the first five labels are pairwise nonadjacent. Since $\sum_i(d_i+a_i)=42$, every nonedge has deficit sum two. The lines $T,A,B$ each spend two units on $O$, leaving two each on the triangle $TAB$. Either all three pairs are mixed or they form a directed triangle.

In the mixed case the [four-inactive-vertex rule](matching.md) gives $E_T\ge2$ and $E_A,E_B\ge4$. In the directed case the two outgoing vectors at each of $T,A,B$ are opposites. By orthogonality of incoming and outgoing vectors, $v_{OT},v_{OA},v_{OB}$ are pairwise orthogonal. For instance, $T\to A$ gives $v_{OT}=-v_{TA}$ and $v_{TA}\perp v_{OA}$. In the scaled inner product $[u,v]=u^\top v/7$ the sum of the three has squared norm twelve. Yet this sum equals $-v_{OC}-v_{OP}$, of squared norm at most eight, a contradiction.

## 2. Graphs and deficit tables

For each row use labels $0,\ldots,6$. Generate every labeled complement with degrees $6-d_i$. Each complement edge is a nonedge $ij$ in $D_p$. Enumerate the integers

$$
0\le t_{ij},t_{ji}\le2,\qquad
\epsilon_{ij}=t_{ij}+t_{ji}-2\ge0,\qquad
\sum_j t_{ij}=a_i.
$$

If $t_{ij}=2$ and $t_{ji}<2$, require $a_i\ge4$ by the [small inactive-set lemma](README.md#2-a-local-obstruction-for-small-inactive-sets). Check both directions. Every actual assignment can be relabeled in the specified order. We include every way of distinguishing the labels of equal degree.

Python selects the higher-numbered neighbors of each vertex in turn, then fills both deficits of an unordered pair together. C++ traverses all $2^{21}$ edge sets for each row and filters by degree. It fills deficits row by row and computes line bounds only after all reverse deficits are known.

## 3. Line tests

Fix line $i$. Each nonedge represents a mate pair with $t_{ij}$ inactive members and $2-t_{ji}$ links. The multiset of nonzero reverse deficits cannot be $\{1\},\{2\}$ or $\{1,2\}$. Otherwise some matching would break just one pair, violating the [last-pair rule](matching.md).

Start with the larger of the basic charge $C_i$ and the local loss $\sum_j\epsilon_{ij}$. Take the maximum with each applicable bound below. Round up to the parity of $a_i$.

* If $a_i$ is odd and there are fewer than three mixed pairs, $E_i\ge3$. If $a_i$ is even and there are mixed pairs but no active pair, $E_i\ge2$. These follow from the [conditions for excess one and zero](excess.md).
* If $a_i=4$ and a double pair has both links, use the [four-inactive-vertex rule](matching.md). If there is another double pair, with reverse deficit $y$, use $E_i\ge4y$. Otherwise the remaining inactive members lie in two mixed pairs, giving $E_i\ge2$. If $d_i=2$ or these mixed pairs have at most one link in total, use $E_i\ge4$.

## 4. Vector tests

Let $X_{ij}$ be the four far corners and $v_{ij}$ the [nine-point patch vector](patch.md). Every nonedge has a nonzero vector. A deficit one gives value two at an isolated corner. Deficits two and zero give value one at every corner. With two deficits of two there are no side edges and a corner has at most its diagonal neighbor inside the array, giving value at least one.

At each label, sum the incident vectors to zero. If every incident nonedge is oriented, meaning deficits two and zero in some order, use [separate cancellation](contraction.md) of incoming and outgoing vectors, with the two groups mutually orthogonal. A two-term zero sum gives opposite vectors. Propagate signs along these relations, rejecting a vector equal to its own negative.

1. Reject any alternating four-cycle of oriented vectors on four distinct labels by the [four-bit argument](alternation.md).
2. Orthogonality is unchanged by sign changes. A zero sum of at most five oriented vectors sharing a label cannot include three pairwise orthogonal vectors, by the same $12\le8$ contradiction as in §1. Only the actual zero-sum groups above are used.
3. If a deficit on $ij$ is one, cancel opposite pairs of summands on the right of [equation (21)](patch.md). Reject if at most one original summand remains. At an isolated corner $v_{ij}$ is two and each original right-hand summand is at most one.
4. Suppose $e,f$ share a label, $v_e=-v_h$, and $h\ne f$ shares a label with $f$. Then no edges join $X_e$ and $X_f$. Both $v_e,v_h$ are nonpositive on $X_f$ and sum to zero. There $v_e$ is the negative of the number of neighbors in $X_e$, as in the [separation lemma](separation.md).

Reject a contradiction between this last rule and either of these required contacts.

* If a line has two inactive vertices in distinct pairs over $p$, the matching between its other fibers exchanges those inactive labels. A fixed label would be active. Thus the two corner sets have edges between them.
* If a degree-three line has two pairs with both deficits one and a third pair with two active members, the mixed pairs must link to different fibers. Otherwise five preserved pairs would force a link on the active pair. In the fiber where a mixed pair breaks, its images must therefore pair across to the images of the active pair. See [the preceding proof, §1](products.md#1-two-impossible-assignments).

## 5. Global sum and verification

For a retained row with last entry $b_p$, include $\tau(b_p-\sum_i C_i)$ in the maximum defining $J_p$ in the [corner product test](products.md). Other assignments keep their old bounds. The contraction multiplier remains zero, so [equation (38)](interval.md) still holds.

The [integer certificate](deficits/) has

$$
\alpha=100000000,\quad\beta=-808854318,\quad
\eta=11969372,\quad \tau=6338438,\quad Q=\eta+6\tau=50000000.
$$

Substituting $D=2(n-2079+9g)$ into $QD>9\alpha g+99\beta$ cancels the grid count, giving

$$
100000000(n-1278)>99\beta+100000000(2079-1278)=23422518.
$$

Thus $n>1278.23422518$ and $3\mid n$ gives $n\ge1281$.

Run these commands from this directory.

```sh
python -B deficits.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --deficits
```

| Check | Python | C++20 |
| --- | ---: | ---: |
| Local rows | 26 | 26 |
| Labeled complements | 49 | 49 |
| Deficit tables after §2 | 495 | 495 |
| After line tests | 179 | 179 |
| After vector tests | 106 | 106 |
| Point graph representatives | 587 | 587 |
| Point margin | At least 3,079 | Minimum 3,471 |
| Grid templates retained | 3,081 / 3,570 | 3,081 / 3,570 |
| Minimum grid margin | 639 | 639 |

C++ evaluates 325,198,974 assignments in the global point test. Python uses branch and bound. The two implementations share the mathematical tests and integer tables, with separate enumerations. The existence of the 99-vertex graph remains open.
