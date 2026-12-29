# Corner products and the bound 1,278

[中文证明](products.zh.md) · [Product argument](moments.md) · [Python](products.py) · [C++20](incidence/audit.cpp) · [Tables](products/)

Let $n$ count unordered pairs of disjoint triangles joined by exactly two edges in a putative $\operatorname{srg}(99,14,1,2)$. Then

$$
\boxed{n\ge1278.}
$$

The main change is the [exclusion of two oriented configurations](moments.md). The [proof of 1,275](separation.md) used a relation among three points of one line to limit these configurations. Now we obtain a stronger local bound at each point, which removes the need for a transfer between points.

Fix $p$ and write $(d,a)$ for a line's grid degree and its number of inactive vertices per fiber. A nonedge $ij$ means that lines $i,j$ are in no common grid. Use the [deficits and excesses](separation.md)

$$
D_p^*=\sum_{ij\ \mathrm{nonedge}}\epsilon_{ij},\quad
\epsilon_{ij}=t_{ij}+t_{ji}-2,\quad
\Delta_p=\sum_{i\ni p}(E_i-C_i).
$$

Here $E_i$ sums the incident $\epsilon$ over the three points of line $i$ and $C_i$ is its [basic charge](excess.md). Each $E_i-C_i$ is a nonnegative even integer. The following rules and the [product argument](moments.md) are all the new inputs.

## 1. Two impossible assignments

Take $O,Z,A,B,P,Q,R$ of degrees $0,0,3,3,4,4,4$ respectively. Both rows are impossible.

| Row | $a_O$ | $a_Z$ | $a_A$ | $a_B$ | $a_P,a_Q,a_R$ |
| --- | ---: | ---: | ---: | ---: | --- |
| I | 3 | 3 | 2 | 4 | 4,4,4 |
| II | 2 | 4 | 2 | 4 | 4,4,4 |

Both rows have $D_p^*=0$. The only nonedge disjoint from $OZ$ is $AB$. By [equation (21)](patch.md) we have $v_{OZ}=v_{AB}$. Neither pair admits a deficit one. Its isolated corner would have value two on its own vector and at most one on the other.

In row I both $O,Z$ have fewer than four inactive vertices, forcing both deficits on $OZ$ to be one by the [small inactive-set lemma](README.md#2-a-local-obstruction-for-small-inactive-sets). This is impossible.

In row II both deficits on $OA$ equal one. Now $O,A$ each have one unit left, so $t_{OZ}=t_{AB}=0$. Therefore $t_{OB}=t_{AZ}=1$, since $P,Q,R$ all send two to $O$ and the only nonneighbors of $A$ are $O,Z,B$.

On line $A$ the mixed pairs from $O,Z$ have one link each. The active pair from $B$ has none. The two links go to different fibers. Otherwise the three grids and the two links would force the last pair to link too. Let $a_-$ be the endpoint of $A$ inactive relative to $O$, and $o_+$ the endpoint of $O$ active relative to $A$. Write $x$ for their common neighbor other than $p$.

In the fiber of $A$ over $a_-$, the pair from $O$ breaks and the pair from $Z$ is preserved. After the grid pairs and the pair from $Z$ are removed, the remaining four vertices must pair across the images of $O$ and $B$. Thus $x$ has a neighbor in $X_{AB}$, giving $v_{AB}(x)<0$.

Now consider line $O$. In the fiber over $o_+$ the pair from $A$ is preserved, so the mate of $x$ still comes from $A$. The vertex $x$ is inactive and its matched neighbor in the opposite fiber is also inactive. Both vertices from $Z$ are active since $t_{OZ}=0$. Therefore $x$ has no neighbor in $X_{OZ}$ and $v_{OZ}(x)=0$, a contradiction.

## 2. Local excess two

Each of these two assignments gives $\Delta_p\ge6$.

| Line | $O,Z$ | $A$ | $B,C$ | $P,Q$ |
| --- | --- | --- | --- | --- |
| I | $(0,0),(0,4)$ | $(2,4)$ | $(3,6)$ | $(4,4)$ |
| II | $(0,2),(0,2)$ | $(2,4)$ | $(3,6)$ | $(4,4)$ |

Here $D_p^*=2$ and all $C_i=0$. If $\Delta_p\le4$, all positive $\epsilon$ must occur on one pair. Otherwise at least three lines have $E_i\ge2$. Both deficits on this unique pair must be two.

Apart from nonedges incident with $O,Z$, only $AB,AC$ are missing. Every outgoing deficit on a nonedge at $B,C,P,Q$ is two. The unique positive pair cannot meet any of these four labels, since then each matching out of that fiber would break just this pair, contrary to the [last-pair rule](matching.md).

In row I this leaves only $ZA$. The double pair of $Z$ at $O$ has both links and the double at $A$ has none. Hence $E_Z=8$ by the [four-inactive-vertex rule](matching.md), a contradiction.

In row II both deficits on $OZ$ are positive. Neither $O$ nor $Z$ can send two elsewhere, leaving only $OZ$. If it has both deficits two, all four nonedges at $A$ are oriented and $AB,AC$ are its only incoming pairs. By [separate cancellation](contraction.md) we have $v_{AB}+v_{AC}=0$. By (21) this sum equals $v_{OZ}$. But without any side edges each corner sees at most its diagonal opposite among the four corners, giving value at least one on $v_{OZ}$. This is impossible.

## 3. Local excess one

Each row below gives $\Delta_p\ge2$.

| Row | Seven pairs $(d,a)$ |
| --- | --- |
| I | $(0,2),(0,2),(2,5),(3,4),(3,6),(4,4),(4,4)$ |
| II | $(0,2),(0,3),(2,6),(3,2),(3,6),(4,4),(4,4)$ |
| III | $(0,2),(1,3),(2,6),(3,2),(4,4),(4,4),(4,4)$ |

In each row $D_p^*=1$ and exactly two lines have positive charge. One of them, of type $(3,4)$ or $(2,6)$, has two active vertices per fiber outside the grids.

**Lemma.** If a line has two such active vertices per fiber and $E_i=2$, the incident $\epsilon$ cannot sum to one at a single point.

Use [fiber types X and Y](balance.md#1-two-active-triangles). If the two active vertices are mates in some fiber (Y), this fiber already accounts for at least two units, leaving zero elsewhere. If all three fibers are X, each has two mixed pairs. The six mixed pairs have at most two links, so they already lose at least two incidences. All double pairs therefore have both links. Removing them and the grid pairs from any matching leaves just two pairs. The matching preserves both or breaks both. At each fiber the total number of links at the two mixed pairs is even, hence so is the local loss.

If $\Delta_p=0$, the unique unit of $\epsilon$ must occur between the two positive-charge lines. This forces the line in the lemma to have exactly one unit at $p$, a contradiction.

## 4. A five-label configuration

For $(0,2),(0,3),(2,3),(2,4),(2,8),(4,4),(4,4)$ we have $\Delta_p\ge2$.

Name the first five lines $O,Z,U,A,B$. Each degree-four line meets every other nonisolated label in the grid graph, so the first five are pairwise nonadjacent. Here $D_p^*=0$. By the small inactive-set lemma the three pairs among $O,Z,U$ are mixed. This exhausts $O$, leaving one unit each at $Z,U$. The line $B$ and both degree-four lines send two to each nonneighbor. Thus $Z,U$ both spend their remaining unit on $A$. Now $A$ has a double pair at $O$ with both links and two mixed pairs. Since $d_A=2$ this gives $E_A\ge4$, while $C_A=0$. The certificate uses only two units.

## 5. Integer certificate

Use [the point and grid tests (30)](balance.md) with the local rules from [the proof of 1,275](separation.md), setting the contraction multiplier $t$ to zero. Exclude both rows in §1 and use the bounds on $\tau\Delta_p$ from Sections 2–4 and the [product argument](moments.md) in the maximum defining $J_p$.

The [integer tables](products/) give

$$
\alpha=100000000,\quad \beta=-811472074,\quad
\eta=11533772,\quad\tau=6411038.
$$

Thus $Q=\eta+6\tau=50000000=\alpha/2$. Using $QD>9\alpha g+99\beta$ and $D=2(n-2079+9g)$ gives

$$
100000000(n-1275)>99\beta+100000000(2079-1275)=64264674.
$$

This gives $n>1275.64264674$ and, since $3\mid n$, $n\ge1278$.

Run these commands from this directory.

```sh
python -B products.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --products
```

Python checks 587 point graphs, 6,910 labelings and 350 cell types, proving a point margin of at least 109. C++ independently enumerates 325,199,006 retained assignments with minimum point margin 3,829. Both retain 3,081 of 3,570 grid templates and find minimum grid margin 639. Both check the twelve-corner partitions. Python also checks the product obstruction. These programs verify finite calculations. The graph reductions are written proofs.
