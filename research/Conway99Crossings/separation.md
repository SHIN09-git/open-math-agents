# Separation on a four-grid line and the bound 1,275

[中文证明](separation.zh.md) · [Tables](separation/) · [Python](separation.py) · [C++20](incidence/audit.cpp)

Let $n$ count unordered pairs of disjoint triangles joined by exactly two edges in a putative $\operatorname{srg}(99,14,1,2)$. Then

$$
\boxed{n\ge1275.}
$$

The [previous bound](balance.md) was 1,272. The [equality analysis](interval.md) restricted the grid count $g$ to 92 if $n=1272$. Here we use the summation method in its first section with one set of tables covering every $g$.

## 1. Separating three corner sets

Fix a point $p$. Record each line $i$ through it by its grid degree $d_i$ and its number $a_i$ of inactive vertices per fiber. The seven lines form the vertices of $D_p$, adjacent when in a common grid. On a nonedge $ij$, write $t_{ij}$ for the deficit of $i$ against $j$. The corresponding mate pair has $t_{ij}$ inactive vertices and $2-t_{ji}$ links. Put

$$
\epsilon_{ij}=t_{ij}+t_{ji}-2\ge0,\qquad
D_p^*=\sum_{ij\ \mathrm{nonedge}}\epsilon_{ij}=\sum_i a_i-2(21-e_p).
$$

Here $e_p$ counts edges of $D_p$. Write $X_{ij}$ for the four far corners of $i,j$ and $v_{ij}$ for the [nine-point patch vector](patch.md).

**Separation lemma.** If $d_i=4$ and $j,k$ are its two nonneighbors, there are no edges from $X_{jk}$ to $X_{ij}\cup X_{ik}$.

Indeed the four grid vectors vanish. The zero sum at $i$ gives $v_{ij}=-v_{ik}$. Each $x\in X_{jk}$ has exactly one neighbor on $i\cup j$, so $v_{ij}(x)=-|N(x)\cap X_{ij}|$. Likewise $v_{ik}(x)=-|N(x)\cap X_{ik}|$. These nonpositive numbers add to zero, proving the claim.

This excludes the following configuration.

| Line | $O$ | $Z$ | $A$ | $B$ | $C$ | $P,Q$ |
| --- | --- | --- | --- | --- | --- | --- |
| $(d,a)$ | $(0,2)$ | $(0,4)$ | $(3,2)$ | $(3,6)$ | $(4,2)$ | $(4,4)$ |

Here $e_p=9$ and $D_p^*=0$, so each nonedge has deficit sum two. Both ends of each of $OA,OC$ have two inactive vertices per fiber. By the [small inactive-set lemma](README.md#2-a-local-obstruction-for-small-inactive-sets), both deficits on each pair equal one. This exhausts $O$, giving $t_{OZ}=0$ and $t_{ZO}=2$. Since $C$ has only $O,Z$ as nonneighbors, $t_{CZ}=t_{ZC}=1$.

On line $Z$ the double pair at $O$ has both links. Its images in the two other fibers are mate pairs. By the [four-inactive-vertex rule](matching.md#1-two-matching-rules), the matching between these two fibers sends each image pair to the two remaining inactive vertices on the opposite side. One of those vertices comes from $C$, so there is an edge from $X_{ZO}$ to $X_{ZC}$. This contradicts separation at $C$.

## 2. Two surplus bounds

Use the [line excess](excess.md) $E_i$ and its basic charge $C_i$. Put $\Delta_p=\sum_{i\ni p}(E_i-C_i)$. The summands are nonnegative even integers.

**First case.** The following list gives $\Delta_p\ge2$.

$$
(0,2),(0,2),(2,6),(3,4),(3,6),(4,4),(4,4).
$$

Here $D_p^*=2$. Only the lines of types $(2,6),(3,4)$ have positive charge. If $\Delta_p=0$, all positive $\epsilon$ must occur on the single pair of those lines. But by [equation (27)](balance.md#1-two-active-triangles) a line of type $(3,4)$ with $E_i=C_i=2$ either has no positive $\epsilon$ at $p$ or has two different partners there with $\epsilon=1$. Neither is possible.

**Second case.** The following table gives $\Delta_p\ge4$.

| Line | $O$ | $T,A$ | $C$ | $P,Q,R$ |
| --- | --- | --- | --- | --- |
| $(d,a)$ | $(0,0)$ | $(2,4)$ | $(2,5)$ | $(4,4)$ |

By [§4 of the last-pair argument](matching.md#4-one-isolated-label-and-three-degree-four-labels), $T,A,C$ are pairwise nonadjacent. Each has one more nonneighbor among $P,Q,R$ against which it has zero deficit. Each spends two units at $O$. Thus $T,A,C$ have budgets $2,2,3$ on their triangle.

Put $x=t_{TC},y=t_{AC}$. We have $x+y\ge1$ since $TC,AC$ require at least four units and $C$ has just three. Also $x+y\le2$ since $TA$ needs at least two. A sum of one would leave a one and a two as the only nonzero reverse deficits at $C$, contrary to the last-pair rule.

If $x=y=1$, both $T,A$ have a double pair with both links and two mixed pairs. Since both have degree two, the [four-inactive-vertex rule](matching.md#1-two-matching-rules) gives $E_T,E_A\ge4$. If $x=2,y=0$ then $t_{CA}=2,t_{CT}=1$. Thus the second double pair at $T$ has only one link, again giving $E_T\ge4$. Interchange $T,A$ in the last possibility. Their charges are zero, proving the bound.

## 3. Summation and verification

Apply [the point test (30)](balance.md) and [the summation (38)](interval.md). Exclude the case in §1 and allow $2\tau,4\tau$ respectively in the maximum defining $J_p$ for the two cases of §2. Neither case belongs to the set $S$ used for the contraction count, so these allowances do not use the same surplus twice. The [integer tables](separation/) have

$$
\alpha=100000000,\quad\beta=-815130350,\quad
\eta=11310146,\quad\tau=6448309,\quad t=2021191.
$$

We have $0\le t\le2\tau$ and $Q=\eta+6\tau=50000000=\alpha/2$. Substitute $D=2(n-2079+9g)$ in $QD>9\alpha g+99\beta$. The grid count cancels, giving

$$
100000000(n-1272)>99\beta+100000000(2079-1272)=2095350.
$$

Since $3\mid n$, we obtain $n\ge1275$.

Run these commands from this directory. Both verifiers use integers and require no optimization software.

```sh
python -B separation.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --separation
```

Python uses branch and bound on 587 point graphs, 6,910 labelings and 350 cell types, proving a point margin of at least 486. C++ independently enumerates the 325,199,012 retained assignments, finding an exact minimum point margin of 3,443. Of 3,570 grid templates both retain 3,081, with minimum margin 621. Both programs check the twelve-corner partitions and integer inequalities. Python also enumerates the contractions. The graph reductions are written proofs.
