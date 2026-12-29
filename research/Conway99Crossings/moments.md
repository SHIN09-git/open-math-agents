# Two product obstructions on the far corners

[中文证明](moments.zh.md) · [Integer cross-check](moments.py) · [Bound of 1,278](products.md)

Fix a point $p$ in a putative $\operatorname{srg}(99,14,1,2)$. Each of the following two lists forces $\Delta_p=\sum_{i\ni p}(E_i-C_i)\ge8$. An ordered pair records a line's grid degree and its number of inactive vertices per fiber. The first four labels are $O,T,U,A$ in both rows.

| Row | $O$ | $T,U$ | $A$ | Remaining three lines |
| --- | --- | --- | --- | --- |
| I | $(0,0)$ | $(1,4)$ | $(2,4)$ | $B=(2,8),\ P,Q=(4,4)$ |
| II | $(0,0)$ | $(1,4)$ | $(2,4)$ | $C,D=(3,6),\ P=(4,4)$ |

The [contraction argument](contraction.md) and [its extension](extremal.md) reduce these lists to two cases. If the three pairs among $T,U,A$ are mixed, each of these lines has a double pair with both links and two mixed pairs. The [four-inactive-vertex rule](matching.md#1-two-matching-rules) gives $E_T,E_U\ge2$ and, as $d_A=2$, $E_A\ge4$. All basic charges vanish, proving the claim in this case.

Otherwise every nonedge is oriented, with deficits two and zero. The earlier arguments obtained a doubled-hexagon Gram matrix and limited the number of occurrences per line. We show that **the oriented cases of these two lists cannot occur at all**. We make no such claim about arbitrary doubled hexagons.

## 1. Two computations of one inner product

Let $X_{ij}$ be the four far corners, $h_{ij}$ the indicator of the nine-point patch and $v_{ij}=Ph_{ij}$, where $P=3I-A_{\rm graph}+J/9$. Use scaled inner products

$$
[u,v]=u^\top v/7.
$$

By $P^2=7P$ and the [oriented patch formulas](cycle.md), every patch vector $v$ here vanishes on $p$ and its fourteen neighbors and satisfies

$$
\sum_{x\in X_{ij}} v(x)=h_{ij}^{\top}v=[v_{ij},v]. \tag{39}
$$

A grid vector vanishes identically. An oriented vector equals one on its own four corners. On another corner set its entries are at most one. They are nonpositive if the sets share a label, since each corner already sees an endpoint of the common line. In particular, on the four corners of a grid any other vector sharing a label with that grid vanishes, by nonpositivity and (39).

For each row we choose $u,w$ with $[u,w]=-2$, requiring ordinary inner product $-14$. Yet summing $u(x)w(x)$ over the 21 groups partitioning the 84 nonneighbors of $p$ gives a lower bound of $-12$.

## 2. Row I

Use the labels in [the Gram computation](contraction.md#2-the-gram-matrix-in-the-directed-case), taking $T\to U\to A\to T$. In cyclic order the six vectors at $O$ are

$$
X=v_{OT},\ S=v_{OQ},\ W=v_{OA},\ R=v_{OP},\ Y=v_{OU},\ C=v_{OB}.
$$

The scaled squared norms are four, consecutive inner products are $-2$, and all other off-diagonal entries vanish. Take

$$
u=Y=v_{AB}=-v_{UA},\qquad w=R=-v_{TP}.
$$

Here $v_{AB}=-v_{UA}$ by the incoming sum at $A$. We also have $v_{TB}=W+R$.

* Each of $OU,AB,UA,OP,TP$ contributes exactly $-2$ by (39), since one of the two factors is constantly one or minus one there.
* On every other group containing $U$ or $A$ we have $u=0$. Both $u$ and $-u$ have a representation sharing that label. Similarly $w=0$ on the remaining groups containing $P$.
* This leaves the labels $O,T,B,Q$. On groups containing $O$ both factors are nonpositive. The grids $TQ,BQ$ share a label with $TP,AB$ respectively, giving product zero.
* Only $TB$ remains. There $u=v_{AB}\le0$ and $w\le1$, so $uw\ge u$ pointwise. The contribution is at least $[Y,W+R]=-2$.

This gives $u^\top w\ge-12$, a contradiction.

## 3. Row II

The [extension argument](extremal.md#1-enlarging-the-set-counted-in-37) already reduces the oriented case to $P$ missing $T$ and $T\to A\to U\to T$. In cyclic order the vectors are

$$
X=v_{OT},\ F=v_{OC},\ W=v_{OA},\ R=v_{OP},\ Y=v_{OU},\ H=v_{OD}
$$

with the same Gram matrix. Take

$$
u=X=v_{AC}=-v_{TA},\qquad w=H.
$$

We use $v_{UC}=-X-F,\ v_{TD}=Y+R,\ v_{UD}=W+X+F$.

* Each of $OT,AC,TA,OD$ contributes exactly $-2$. On every other group containing $T$ or $A$ we have $u=0$.
* This leaves the labels $O,U,C,D,P$. Both factors are nonpositive on the remaining groups containing $O$. The grids $CD,CP,DP$ each share a label with $AC$ or $OD$, so the product vanishes there.
* On the grid $UP$ we have $Y=R=v_{UD}=0$, hence $v_{TD}=0$. The sum at $D$ gives $H+v_{TD}+v_{UD}=0$, so $w=0$.
* On $UC$ we have $u\le0$ and $uw\ge u$, giving at least $[X,-X-F]=-2$. On $UD$ we have $w\le0$ and $uw\ge w$, giving at least $[H,W+X+F]=-2$.

Again the sum is at least $-12$, eliminating the last oriented case.

## 4. Cross-check

Run `python -B moments.py`. The program expresses the patches in the first five vectors of each cyclic list. It enumerates their possible values at one corner. Integers from $-4$ to $1$ suffice, since a corner on a different patch sees at most four corners and one initial endpoint there. After imposing shared-label signs and vanishing conditions, the program combines four corners subject to the five sums (39). Minimizing the product sum independently in each group gives $-12>-14$ in both cases. The written argument does not require this enumeration.
