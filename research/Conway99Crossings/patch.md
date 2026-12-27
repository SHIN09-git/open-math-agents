# Nine-point patches and projections onto rows

Let $n$ count unordered pairs of disjoint triangles with exactly two joining edges in a putative $\operatorname{srg}(99,14,1,2)$. Let $g$ count the induced $3\times3$ rook graphs (grids). We prove

$$
\boxed{8n>9206+9g,\qquad n\ge1257.}
$$

The only grid counts compatible with $n=1257$ are $92,93,94$. [中文证明](patch.zh.md)

We use the [lines, deficits and crossings](README.md#1-lines-grids-and-deficits), the [line charges and weighted count](excess.md), the [local improvements](incidence.md#2-two-local-improvements) and [Sections 1–3 of the ruling argument](ruling.md) with its [colouring lemma](colour.md). This proof uses their reductions and one new set of integer tables. No earlier numerical bound is needed.

## 1. When a directed deficit cannot be one

At a point $p$ the seven lines through it form the vertices of $D_p$. Two are adjacent in $D_p$ if they are in a grid together. Denote their degrees by $d_i$ and write $e=e_p$ for the number of edges.

**Lemma.** If one directed deficit on a nonedge $ij$ is one, at least two nonedges of $D_p$ are disjoint from $ij$.

Let $h_{ij}$ indicate the nine points on the two lines $T_i,T_j$ and their four far corners, counted without repetitions. Put $P=3I-A+J/9$, where $A$ is the adjacency matrix of the 99-vertex graph and $J$ is all ones. Write $v_{ij}=Ph_{ij}$. For an edge of $D_p$, $v_{ij}=0$ by internal degree four and the unique exterior neighbor property.

Recall the patch sum from the [exceptional degree argument](excess.md#4-verifying-the-point-test). For each $i$,

$$
\sum_{j\ne i}h_{ij}=(A+4I)\mathbf1_{T_i},\qquad
\sum_{j\ne i}v_{ij}=0.
$$

Indeed each point of $T_i$ is counted six times, and each exterior neighbor of $T_i$ once. The second equality follows from $P(A+4I)=0$. Summing the second identity over all $i$ shows that the sum over unordered pairs vanishes. The sum over pairs incident with $i$ or $j$ is $-v_{ij}$, by adding their two identities and removing one copy of $v_{ij}$. Thus

$$
v_{ij}=\sum_{\{k,l\}\cap\{i,j\}=\varnothing}v_{kl}. \tag{21}
$$

Suppose a deficit is one. The other is one or two by (1). Within the $2\times2$ array of far corners there is either one side edge or two side edges meeting at one corner. There is no diagonal. In fact a corner adjacent to the diagonally opposite corner and to a side neighbor would have three common neighbors with the opposite endpoint of one of the two initial lines. Those three would be the two corners just mentioned and the near endpoint of that line. Every diagonal meets the given side edge.

Consequently there is an isolated corner $x$ in the four-corner graph. It has exactly two neighbors in the patch, so $v_{ij}(x)=3-2+1=2$. It lies outside every patch on the right of (21), since its two common neighbors with $p$ lie on $T_i,T_j$. For every such patch $v_{kl}(x)\le1$, with value zero for grids. This proves the lemma. $\square$

Call a nonedge $ij$ restricted when

$$
10-e+d_i+d_j\le1.
$$

The left side counts nonedges on the other five vertices. On a restricted nonedge both deficits are even. In the [ordinary point test](excess.md#4-verifying-the-point-test) a nonneighbor $j$ with $a_j<4$ already needs at least one unit from $i$, or two units when $a_j=0$. Require two whenever $ij$ is restricted and $a_j<4$. Also require $a_i$ even if every nonedge at $i$ is restricted. These tests are necessary since $a_i$ is the sum of the deficits from $i$.

## 2. Two inequalities for each row and column

Fix a grid $G$ and a ruling, say the rows $T_i,T_j,T_k$. Write $S_R=a_i+a_j+a_k$. Project each exterior point onto its unique neighbor in the grid. Let $b_{ij}$ count disjoint lines projecting twice into row $i$ and once into row $j$. By the [colour count](colour.md#1-colouring-by-rows),

$$
b_{ij}+b_{ji}=S_R,\qquad b_{ij}+b_{ik}=3a_i.
$$

Let $c_i$ count crossings of $G$ with centre in $T_i$ whose chosen pair of opposite edges is in rows $T_j,T_k$. Each gives one line counted by $b_{ji}$ and one counted by $b_{ki}$. Indeed the matched edges in the other grid $H$ project onto those two row edges, and the tip on each matched line projects onto the centre $p$. The singleton projection recovers $p$. This point and either endpoint of the matched edge determine $H$, so within each count the assignment is injective.

It follows that

$$
c_j+c_k\le b_{kj}+b_{jk}=S_R,\qquad
2c_i\le b_{ji}+b_{ki}=2S_R-3a_i. \tag{22}
$$

The first left side counts hits on $T_i$ in $G$. The second counts the two lines supplied by each relevant crossing centred on $T_i$. Both inequalities also hold for columns.

## 3. Inserting the bounds into the grid test

Use nonnegative multipliers $\rho_i,\xi_i$ for the respective bounds in (22), separately in each ruling and grid. For a crossing hitting rows $j,k$ with centre in row $i$, add

$$
\rho_j+\rho_k+2\xi_i
$$

to its cost on this grid. Use the analogous cost if it hits columns. In the cell test the cost is multiplied by the number of crossings $k(G,p)$ at that cell, as in (13). This uses the minimum over directions as a lower bound even when those crossings choose different directions.

By (22), the added costs summed over crossings in the given ruling are at most

$$
\sum_{i\in R}a_i\left(\sum_{t\in R}(\rho_t+2\xi_t)-3\xi_i\right).
$$

Therefore add the parenthesis to $h_{G,T_i}$ of [(13)](excess.md#3-a-weighted-count) **before** taking the maximum over the endpoints of the interval for $a_i$. Repeated labels are counted with multiplicity. The modified maximum dominates the old linear expression at the actual $a_i$ plus this correction. The new costs thus cancel in the summation. For a ruling forced to zero by two zero caps, all three linear terms vanish. Retain the correction $9\mu c_0(G)$ from the [ruling argument](ruling.md#1-the-grid-correction).

## 4. Certificate and summation

Use the [coefficients](patch/bound_coefficients.txt), [cell weights](patch/bound_cells.txt) and [tip prices](patch/bound_tips.txt) in the formats of the ruling argument. The [projection prices](patch/bound_axes.txt) list two triples of labels, followed by terms such as `r01=67090`. Here `r` means $\rho$, `x` means $\xi$, the next digit is the side (0 for the first triple and 1 for the second), and the last digit is the label. Missing entries are zero.

$$
\begin{aligned}
\alpha&=5346000,& \beta&=-44556000,& B&=165536,\\
\eta&=594000,& \tau&=297000,& \mu&=165325 .
\end{aligned}
$$

The point test of [Sections 2–3](ruling.md#2-local-tests-and-summation) uses the clique test for positive excess and the restrictions of §1 above. The grid test uses §3 above. As in the ruling argument, $D=2(n-2079+9g)$, $Q=\eta+6\tau=2376000$ and

$$
QD>9g\alpha+99\beta=\frac Q4(81g-7426).
$$

Equivalently $8n>9206+9g$. If $g\le91$ then $D\ge0$ implies $n\ge1260$. For $g\ge92$ we have $8n>10034>8\cdot1254$. Since $3\mid n$ we obtain $n\ge1257$. At $g\ge95$, $8n>10061>8\cdot1257$. Thus $n=1257$ would require $(g,D)$ equal to $(92,12),(93,30)$ or $(94,48)$.

## 5. Reproduction

Run the [Python 3.10+ verifier](patch.py) from this directory or compile the [C++20 verifier](incidence/audit.cpp). Neither needs an optimizer.

```sh
python -B patch.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --patch
```

Both programs cover 587 seven-vertex graphs and 350 cell types. Python checks 6,910 label assignments and gives a point margin of at least 84 by bounding partial assignments. C++ counts disjoint nonedges directly and checks 325,479,614 assignments of the seven inactive counts. The exact minimum point margin is 4,395. Among the 3,570 grid templates, 489 violate the forced-zero rule and both programs give minimum margin 201 on the remaining 3,081. The two programs verify the finite inequalities. The graph reductions have not been formalized.
