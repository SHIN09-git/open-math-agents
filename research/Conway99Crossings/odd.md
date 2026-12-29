# Odd line excess gives at least 1,302 triangle pairs

[中文证明](odd.zh.md) · [63 local cases](odd/bound_shapes.txt) · [Integer coefficients](odd/) · [Python](odd.py) · [C++20](incidence/audit.cpp) · [Index](README.md)

Let $n$ count unordered pairs of disjoint triangles joined by exactly two edges in an $\operatorname{srg}(99,14,1,2)$. Then

$$
\boxed{n\ge1302.}
$$

Call triangles lines and induced $3\times3$ rook graphs grids. If a line lies on six grids, the [twenty-line count](red_cube.md) gives $n\ge1350$. Below we assume there is no such red line. Section 1 supplies a global correction, Sections 2–4 improve three local matching bounds and Section 5 rules out a directed configuration. Section 6 includes a numerical example.

## 1. Three zeroes on a line

At a vertex $p$, label the seven incident lines $0,\ldots,6$. In $D_p$ two of them are adjacent if they lie on a common grid. Write $e_p=|E(D_p)|$ and let $d_i$ be the degree of line $i$, equivalently the number of grids containing it.

For a line $i$, the twelve neighbours off the line at each of its three points form a fibre. Each fibre contains six adjacent pairs, called mates. Two fibres are joined by a perfect matching. A vertex is inactive if it lies in no triangle across the three fibres. Each fibre contains $a_i$ inactive vertices. For a nonedge $ij$ of $D_p$ let $t_{ij}$ count the inactive vertices relative to $i$ on $j$ away from $p$. The [basic counts](README.md) give

$$
\epsilon_{ij}=t_{ij}+t_{ji}-2\ge0,\qquad
D_p^*=\sum_{ij\notin E(D_p)}\epsilon_{ij}=\sum_{i=0}^6(d_i+a_i)-42 ,
$$

where we sum over unordered pairs of distinct labels. For a line $T$ let $E_T$ sum the excesses involving $T$ at its three points. Remove all mate pairs belonging to grids on $T$. A link means a matching sends a remaining mate pair to a mate pair. If the three matchings give $f$ links in total, the [line identity](excess.md) reads

$$
E_T=3a_T-2f.
$$

Mark the lines with $(d_T,a_T)=(0,3)$. Each has odd nonnegative $E_T$, so at least one of its three vertices has $D_p^*>0$. If $k_p$ is the number of marked lines through $p$, put

$$
H_p=k_p(1-3\,\mathbf1_{\{D_p^*>0\}}).
$$

A marked line contributes at most $1+1-2=0$ across its three vertices. Thus $\sum_p H_p\le0$. We may add $8000H_p$ to the left side of the [point inequality (30)](balance.md) without increasing its global upper bound. This correction may be used together with local lower bounds on line excess.

## 2. The fifth inactive vertex

Relative to line $i$, the pair indexed by $j$ in the current fibre has $t_{ij}$ inactive members and $2-t_{ji}$ links. A pair with one inactive member is mixed.

Suppose $a_i=5$ and two double-inactive pairs in the current fibre each have two links, while a mixed pair has none. Then $E_i\ge5$.

In each of the other two fibres the images of the two double-inactive pairs account for four inactive vertices. The remaining inactive vertex is the image of the inactive member of the mixed pair. These last two images cannot be matched to one another, as they would form an active triangle with their preimage. Thus each is matched into one of the two double-inactive pairs on the other side. The two mixed pairs cannot be linked, and at most one double-inactive pair can be preserved. Double-active pairs outside grids have no links. Consequently $f\le4+1$ and $E_i\ge15-10=5$.

## 3. Three broken pairs on a degree-two line

For each nonedge $ij$, let $X_{ij}$ consist of the four far corners. Write $b_{ij}$ for the indicator of the union of these corners and the two lines. Use the [nine-vertex vectors](patch.md) $v_{ij}=Pb_{ij}$, where $P=3I-A+J/9$, $A$ is the adjacency matrix and $J$ the all-ones matrix. Scale inner products by $[u,v]=u^\top v/7$.

Suppose $(d_i,a_i)=(2,2)$. Outside the grids in the current fibre there are two mixed pairs with deficits $(1,1)$ and two double-active pairs. If for some such mixed pair $j$ and double-active pair $k$ we have

$$
v_{ik}=-v_{jk},
$$

then $E_i\ge2$.

Suppose $E_i=0$. Each fibre then has two mixed pairs, each with exactly one link. Thus there is one mixed link between each two fibres. The two mixed pairs in the current fibre are preserved towards different fibres. Consider the matching that breaks pair $j$. It preserves the two grid pairs and the other mixed pair. It breaks the three remaining pairs since a double-active pair outside a grid has no link. On the three image pairs the mate edges join each two labels once, as the multigraph is loopless and 2-regular.

This gives an edge between $X_{ij}$ and $X_{ik}$. But on $X_{ij}$ both $v_{ik}$ and $v_{jk}$ are nonpositive. Being negatives of each other they must vanish. The former coordinate is minus the number of neighbours in $X_{ik}$, a contradiction. By parity $E_i\ge2$.

We only need one way of recognizing this relation. Write $k\to i$ when $(t_{ki},t_{ik})=(2,0)$. If all nonedges incident to $k$ are directed and its only out-arcs go to $i,j$, then its [outgoing sum is zero](oriented.md), giving the required relation.

## 4. Two edge counts differ by exactly two

Each two-digit entry records $d_i,a_i$, in that order. Consider

`02 04 32 32 36 36 44`.

Of the three labelled complements, only two deficit tables satisfy the [basic restrictions](deficits.md). They differ by interchanging 4 and 5. The four mixed pairs $02,03,12,13$ have deficits $(1,1)$. The remaining nonedges are the following arrows, where `ij` denotes $i\to j$.

`10 40 50 60 41 51 61 42 53`

Put $z=v_{01}$, $a=v_{02}$, $b=v_{03}$, $c=v_{12}$ and $d=v_{13}$. Each has scaled squared norm four. For a directed pair or a pair with deficits $(1,1)$, there are two edges within the corners and sixteen edges on the nine vertices. Write

$$
M=|E(X_{02},X_{03})|,\qquad N=|E(X_{12},X_{13})|.
$$

The [corner identity](oriented.md) gives $[a,b]=-M$ and $[c,d]=-N$. Only $24,35$ are nonedges disjoint from $01$. By [(21)](patch.md) and the vanishing sums at labels 2 and 3,

$$
z=v_{24}+v_{35}=-(a+b+c+d).
$$

At 1 the arrow for $z$ is outgoing and those for $v_{14},v_{15},v_{16}$ are incoming. An outgoing and an incoming group at the same label have no edges between them. The outgoing group contains its own mates in the two far fibres, and matchings between fibres preserve activity. This pairwise orthogonality still holds in the presence of other mixed pairs. Taking the product with $z$ of the vanishing sum at 1 gives $[z,c+d]=-4$, hence $[z,a+b]=0$. Thus

$$
8-2N=[c+d,c+d]=[a+b+z,a+b+z]=8-2M+4,
\qquad \boxed{M-N=2}.
$$

We claim $\sum_i E_i\ge4$. If the sum is at most two, the [four-inactive matching rule](matching.md) gives $E_1\ge2$, forcing $E_0=0$ and $E_1=2$.

* At 0 the two mixed pairs are preserved towards different fibres. Hence no mate edges join their images inside either fibre. Between the two far fibres the matching must interchange the two inactive names, since keeping a name would give an active triangle with its preimage. Active names are preserved. Thus $M=2$.
* At 1 the pair labelled 0 is double-inactive and has two links. The mixed pairs each have one. If $k$ of the two far fibres have the other two inactive vertices mated to each other, the same matching rule gives $2=E_1=12-2(4+k)$. Thus $k=1$, producing an edge between $X_{12}$ and $X_{13}$, so $N\ge1$.

This contradicts $M-N=2$. All $a_i$ are even, so the sum is at least four.

## 5. A forced alternating square

We exclude the assignment

`04 20 24 28 40 44 44`.

Here $\sum_i(d_i+a_i)=42$. By the [parity argument for directed deficits](oriented.md), all nonedges are directed. Six labelled complements give just two assignments. Up to interchanging labels 5 and 6, take

`01 20 30 04 50 60 21 31 51 32 62 34`.

The outgoing sum at 0 and incoming sum at 4 give $x=v_{01}=-v_{04}=v_{34}$. The outgoing sums at 2 and 5 give $v_{12}=-v_{02}$ and $v_{15}=-v_{05}$, both orthogonal to $x$. At 1,

$$
x+v_{12}+v_{13}+v_{15}=0,\qquad [x,v_{13}]=-4.
$$

Both squared norms are four, so $v_{13}=-x$. This gives the [forbidden alternation](alternation.md) on $0,1,3,4$.

## 6. Global sum and verification

Use the [red-free point and grid tests](redfree.md), retaining 421 point graph representatives. Exclude the [two earlier assignments](oriented.md) and the one in Section 5. For each of the [63 local cases](odd/bound_shapes.txt), enumerate labelled complements and deficits as in the [deficit test](deficits.md). At a line take the maximum of its previous bound and the applicable bounds of Sections 2–3. Sum over the seven lines, taking the maximum with four for the assignment of Section 4. Minimize over surviving tables. When combining this with other local estimates use the maximum as in [(30)](balance.md).

The [coefficients](odd/bound_coefficients.txt) include $\alpha=1000000$, $\beta=-7877000$, $B=26579$, $\eta=151118$, $\tau=58147$. Add the correction from Section 1 separately. For example, take `03 03 32 32 36 36 44` with just $24,35$ missing on the last five labels. Then $e_p=8$, the number of disjoint edge pairs is $m_p=10$, $D_p^*=0$ and $k_p=2$. The four degree-three labels have total inactive count sixteen, the degree-four label four. Substituting the two [cell weights](odd/bound_cells.txt) in (30) with $L_p\ge2\tau$ gives a margin of at least

$$
\begin{aligned}
&40\cdot26579+4(146232+97838)-16\cdot102311-4\cdot102118\\
&\quad+2\cdot58147+2\cdot8000-(8000000-7877000)=3286 .
\end{aligned}
$$

Write $g$ for the number of grids and $D=\sum_p D_p^*=2(n-2079+9g)$. Since $\sum_p H_p\le0$, the sum in [(38)](interval.md) still gives

$$
QD>9\alpha g+99\beta,\qquad Q=\eta+6\tau=500000.
$$

Substituting $D$ cancels $g$ and gives $1000000(n-1299)>177000$. Thus $n>1299.177$ and $3\mid n$ implies $n\ge1302$. The [six-vertex counts](four.md) give at least $209286+1302=210588$ induced hexagons and at most $(4158-1302)/3=952$ induced triangular prisms. The existence problem remains open.

Check the [four-line theorem](clique/README.md) and [vertex bound of 11](density/README.md) separately. Run the two integer tests below from this directory. Neither requires a linear programming solver.

```sh
python3 -B odd.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --odd
```

| Check | Python | C++20 |
| --- | ---: | ---: |
| Labelled complements for the 63 rows | 613 | 613 |
| Deficit tables / after line tests / after vector tests | 3,433 / 1,196 / 917 | 3,433 / 1,196 / 917 |
| Point margin | at least 6 | minimum 1,523 |
| Admissible grid templates | 3,081 / 3,570 | 3,081 / 3,570 |
| Minimum grid margin | 5 | 5 |

Python charges $-16000$ per marked line before any pruning, then restores $24000$ per such line at completed assignments with $D_p^*=0$. C++ tests 313,090,779 assignments directly. In Section 5 Python verifies coverage by the arc list. C++ produces one symmetric Gram matrix for each labelling and checks the four consecutive inner products of $-4$. The programs verify the finite enumerations and arithmetic. The proofs of the matching and vector lemmas are given above.
