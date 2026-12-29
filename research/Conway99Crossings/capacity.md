# Selection capacity gives a lower bound of 1,317

[中文](capacity.zh.md) · [Index](README.md) · [210 local scores](capacity/bound_shapes.txt) · [Python](capacity.py) · [C++20](incidence/capacity.cpp)

**Theorem.** Let $n$ count unordered pairs of disjoint triangles joined by exactly two edges in an $\operatorname{srg}(99,14,1,2)$. Then

$$
\boxed{n\ge1317.}
$$

Call a triangle a line and an induced $3\times3$ rook graph a grid. The degree $d_T$ of a line counts its grids. A line of degree six is red. With a red line, the [twenty-line count](red_cube.md) gives $n\ge1350$. Assume there is no red line, so $d_T\le4$ by the [basic count](README.md).

The proof uses a single point inequality, the [four-line theorem](clique/README.md) and earlier local lemmas. It needs neither grid weights nor a prior upper bound on the number of grids through a point.

## 1. The smaller of the two degrees

Let $D_p$ have as vertices the seven lines through $p$, adjacent when they share a grid. Write $F$ for its complement. Let $e_p,m_p$ count edges and unordered pairs of disjoint edges of $D_p$, respectively. Write $g$ for the number of grids and $M=\sum_p m_p$. Then

$$
\sum_p e_p=9g,\qquad m_p=\binom{e_p}{2}-\sum_{T\ni p}\binom{d_T}{2}.
$$

Put $r_T=\min(d_T,2)$. In the [crossing count](README.md) each pair of disjoint edges defines a crossing of grids that selects two pairs counted by $n$. A pair can be selected at most twice, using different grids on each side if selected twice. Hence

$$
2M\le\sum_{\{T,U\}\text{ counted by }n}\min(r_T,r_U). \tag{1}
$$

Each point of $T$ has a fibre of twelve neighbours off $T$. Each fibre has $a_T$ inactive points, those off the triangles meeting all three fibres. For each specified tip on $T$ exactly $a_T$ pairs counted by $n$ use that side and tip. Apply $2\min(r,s)=r+s-|r-s|$ to (1) to get

$$
4M\le\sum_p\sum_{T\ni p}r_T a_T-\sum_{\{T,U\}\text{ counted by }n}|r_T-r_U|. \tag{2}
$$

For $h=0,1$, use the class of lines with $d_T\le h$. Fix $py$ and take the line on that edge as base. Consider the matching from the fibre at $p$ to the fibre at $y$. Adjacent points in a fibre are mates. A pair splits when its images are no longer mates. The degree of a mate pair on the $p$ side is the degree of the line it forms with $p$. Let $S_h(p)$ count neighbours $y$ for which exactly one pair of this class splits on that side. Pairs outside the class may split as well. Put $S_p=S_0(p)+S_1(p)$.

The [even-cycle count](bridges.md) gives $\sum_p S_p\le2\sum|r_T-r_U|$. The number of thresholds separating two lines is $|r_T-r_U|$ and each pair has two joining edges. Substitution in (2) yields

$$
\sum_p\left(16m_p-4\sum_{T\ni p}r_Ta_T+2S_p\right)\le0. \tag{3}
$$

## 2. A point inequality

Index the lines through $p$ from 0 to 6. For $ij\in F$ let $t_{ij}$ count the points of $j$ other than $p$ that are inactive relative to $i$. Put $\epsilon_{ij}=t_{ij}+t_{ji}-2\ge0$. We have

$$
D_p^*=\sum_{ij\in F}\epsilon_{ij}=\sum_{i=0}^6 a_i-2(21-e_p),\qquad
D=\sum_p D_p^*=2(n-2079+9g).
$$

Write $E_i$ for the sum of the $\epsilon$ involving line $i$ at its three points, and $P_p=\sum_{i\ni p} E_i$. Each $\epsilon$ has two ends and each $E_i$ occurs at three points, so $\sum_p P_p=6D$. By the [line identity](excess.md), $E_i=3a_i-2f_i$ where $f_i$ counts preserved mate pairs outside the grids in all three matchings.

We verify

$$
\boxed{16m_p-4\sum_{i\ni p} r_i a_i + 9D_p^* + K_p \ge 78e_p-602},
\qquad K_p=5P_p+2S_p. \tag{4}
$$

To see the consequence, sum over the 99 points and use (3). Then

$$
78\cdot9g-99\cdot602\le(9+6\cdot5)D=78(n-2079+9g).
$$

The grid terms cancel, giving $78(n-1314)\ge72$. Since $2n=3\sum_T a_T$, we have $3\mid n$ and thus $n\ge1317$. By the [six-vertex identities](four.md), there are at least $209286+1317=210603$ induced hexagons and at most $(4158-1317)/3=947$ induced triangular prisms. Existence remains open.

## 3. Verifying (4)

There are 454 isomorphism classes of seven-vertex graphs of maximum degree at most four with no four-clique. Try $0\le a_i\le12-2d_i$, excluding one. For every label set $X$ we need $\sum_{i\in X}a_i\ge2|F[X]|$. Also $a_i$ is at least the number of its neighbours $j$ in $F$ with $a_j<4$, plus the number with $a_j=0$. These are consequences of the two-way deficit bound and the [small inactive set lemma](README.md).

Use the [basic line bound](excess.md) $C_i$. For $u=12-2d_i-a_i$ equal to $1,2,3$ it is $3,2,3$ respectively. Otherwise it is $u\bmod 2$. With the [singleton bounds](bridges.md) $L_0,L_1$, first try

$$
K_p\ge5\max\left(\sum_i C_i,2D_p^*\right)+2(L_0(p)+L_1(p)). \tag{5}
$$

Group the remaining cases by the sorted list of seven pairs $(d_i,a_i)$, using `24` to denote $(2,4)$. Apart from the four exclusions in §4, there are [210 rows](capacity/bound_shapes.txt). The last column is a lower bound on $K_p$, or a dash for impossibility. Take the maximum with (5).

**Checking a row.** Enumerate all labelled complements and directed deficit tables for it. Obtain a lower bound $b$ on $P_p$ using the [line and vector tests](deficits.md), [parity](odd.md), [four mate pairs](mates.md) and the [cut identity](cuts.md). For three rows also take the maximum with the following earlier results. All $C_i$ vanish on these rows.

| Assignment | Lower bound on $b$ | Proof |
| --- | ---: | --- |
| `00 04 24 24 28 44 44` | 6 | [Alternating signs](cycle.md) |
| `00 04 24 24 36 36 44` | 6 | [Neighbour pairs, §5](neighbors.md) |
| `00 14 14 24 28 44 44` | 8 | [Products on four corners](moments.md) |

For each base line $i$ there are two matchings out of the fibre at $p$. Label $j$ splits $t_{ji}$ times. Put it on both sides for two, either side for one and neither side for zero. Discard choices with exactly one split on either side, since a matching preserving all but one pair also preserves the last pair. Count one for each side and threshold $h$ with just one split label of degree at most $h$. Minimize the sum for each base line and add the seven minima to get $s\le S_p$. If there is no choice, discard this table.

The default bound is $5b+2s$. Apply the next two refinements to individual deficit tables, then take the minimum over all surviving tables in a row.

**When $b=0$.** Every line has basic bound zero and each $E_i$ is even. If $P_p>0$, then $K_p\ge10+2s$. If $P_p=0$, consider any base with $a_i=2$ and two pairs of deficits $(1,1)$. These labels must split in different matchings. Indeed, the [zero excess rule](excess.md) gives two mixed pairs in each fibre, each with exactly one link. There is one such link between each two fibres, so the two labels are preserved in different matchings and also split in different matchings. Recompute $s$ under this condition to get $z$. Use $\min(2z,10+2s)$, retaining only the second term if the zero case is impossible.

**Four mixed pairs.** On `02 02 24 26 26 44 44`, direct comparison leaves only the following table when $b<8$. It has $b=6$, $s=4$. The digits in each entry give $i,j,t_{ij},t_{ji}$.

```text
0111 0211 0302 0402 0502 0602 1211 1302 1402 1502 1602 2311 2411 3411
```

Use the [corner vectors](cuts.md) $v_{ij}$ with scaled product $[u,v]=u^\top v/7$. Write $w(e,f)=-[v_e,v_f]$, the number of edges between the corner groups for two pairs sharing a label. For the cut $\{0,1,2\}$, the only edge internal to the complement is 34. Hence

$$
v_{01}+v_{02}+v_{12}=v_{34},\qquad
w(01,02)+w(01,12)+w(02,12)=4.
$$

The second identity follows since all four scaled squared norms are four. At base 0 or 1, the two inactive points come from different pairs. The matching between the other two fibres must interchange their labels, contributing at least two to each of the first two terms. Thus $w(02,12)=0$.

At base 2 the pairs 0, 1, 3, 4 are all mixed and each splits once. If 0 and 1 split in different matchings, then with the two singletons already supplied by bases 0 and 1, each threshold counts at least four. Thus $S_p\ge8$.

If 0 and 1 split in the same matching, it cannot split just these two pairs since that would give a mate edge between the groups. Nor can it split three pairs, leaving a single split for the other matching. Thus one matching splits all four and the other preserves all four. In the target fibre of the latter, the four mixed pairs have each used their only link. The third matching contributes none. Hence $E_2=3\cdot4-2\cdot4=4$. Also $E_3,E_4\ge2$, so $P_p\ge8$. Together the two cases give

$$
K_p\ge\min(5\cdot6+2\cdot8,\ 5\cdot8+2\cdot4)=46.
$$

## 4. Four exclusions

The [directed tests](oriented.md) exclude `10 14 24 28 40 44 44` and `04 10 24 28 36 40 44`. The [alternating square](odd.md) excludes `04 20 24 28 40 44 44`.

The last case is `10 24 24 28 30 44 44`, with $D_p^*=0$. Only two labels have $a_i$ strictly between zero and the cap. A mixed pair would give these two labels one odd entry each, contrary to even row sums. Write $ij$ for the arrow $t_{ij}=2$. The 82 labelled complements give six orientations in total. Up to swapping 1 and 2 or 5 and 6, two remain.

| Case | Arrows | Copies | Total row choices |
| --- | --- | ---: | ---: |
| A | `10 20 30 50 60 21 31 14 32 52 34 64` | 4 | 84 |
| B | `10 20 30 50 60 31 14 51 32 24 62 34` | 2 | 79 |

Number the arrows from zero in the displayed order. For a corner $x$ write $r_i=v_i(x)$ with subscripts now indexing arrows. By [§3 of the directed proof](oriented.md), for any integer triple $(i,j,c)$ the sum of $c(r_i-7[x\in X_i])r_j$ over all corners is zero. Use the respective lists of triples in [`TERMS`](capacity.py). In lexicographic order `01 02 … 56` the 21 minima over single rows in each group are

```text
A   5 0 -7 0 5 5 7 -1 -2 0 0 -2 0 -2 0 -2 -2 0 0 -3 0
B   0 0 -6 0 1 1 0 1 0 1 0 1 0 0 1 1 0 0 0 0 0
```

Each list sums to one. Each group has four corners, so the total is at least four, a contradiction. The C++ check independently enumerates 30 symmetric matrices for the six orientations and compares product bounds without reading either coefficient list.

## 5. Reproduction

Check the [four-line theorem](clique/README.md) separately. In this directory run

```sh
python3 -B capacity.py
cd incidence
g++ -O3 -std=c++20 capacity.cpp -o capacity
./capacity
```

| Check | Python | C++20 |
| --- | ---: | ---: |
| Labelled complements | 1,739 | 1,739 |
| Deficit tables / after line tests / after initial vector tests | 17,631 / 3,715 / 2,861 | 17,631 / 3,715 / 2,861 |
| Removed by clique, cancellation and split tests, in order | 45 / 120 / 1,170 | 45 / 120 / 1,170 |
| Removed by norm 14 and three-term tests | 226 / 2 | 226 / 2 |
| Raised by last pair and cut identity | 258 / 2 | 258 / 2 |
| Raised by zero excess and four mixed pairs | 3 / 1 | 3 / 1 |
| Point graphs / minimum margin bound | 454 / 0 | 454 / 0 |

Python uses dynamic programming to bound the cost of unassigned labels. C++ checks 313,911,511 assignments meeting the preliminary constraints. It consults the table on 1,572 nonpositive preliminary margins and finds 381 final equalities. Local equality alone does not establish realizability.
