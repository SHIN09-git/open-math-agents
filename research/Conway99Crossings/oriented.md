# Two exclusions from directed deficits give a bound of 1,296

[中文](oriented.zh.md) · [Three integer inequalities](oriented.py) · [Independent product test](incidence/oriented.hpp) · [38 local cases](oriented/bound_shapes.txt) · [Global check](incidence/audit.cpp) · [Index](README.md)

Let $n$ count unordered pairs of disjoint triangles joined by exactly two edges in an $\operatorname{srg}(99,14,1,2)$. Then

$$
\boxed{n\ge1296.}
$$

Call triangles lines and induced $3\times3$ rook graphs grids. A line on six grids is red. If one exists, the [count on twenty lines](red_cube.md) gives $n\ge1350$. We therefore need the numerical bound only in the absence of red lines. The two local exclusions in Sections 1–4 hold without that hypothesis.

## 1. Three orientations

At a vertex $p$ label the incident lines $0,\ldots,6$. Line $i$ lies on $d_i$ grids and has $a_i$ inactive vertices in each fibre. A fibre consists of the twelve vertices off the line adjacent to a specified vertex on it. Inactive vertices lie on no triangle across the three fibres. See the [basic counts](README.md#1-lines-grids-and-deficits).

Let $F$ consist of pairs of lines at $p$ that do not share a grid. For $ij\in F$ let $t_{ij}$ count the vertices of $j$ other than $p$ that are inactive relative to $i$. Then

$$
0\le t_{ij}\le2,\qquad t_{ij}+t_{ji}\ge2,\qquad
\sum_{j:\,ij\in F}t_{ij}=a_i,\qquad \deg_F(i)=6-d_i.
$$

We exclude the following assignments. Each entry gives $d_i$ followed by $a_i$.

| Case | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| A | 10 | 14 | 24 | 28 | 40 | 44 | 44 |
| B | 04 | 10 | 24 | 28 | 36 | 40 | 44 |

Both satisfy $\sum_i(d_i+a_i)=42$, so each pair has total deficit two. If $a_i$ equals zero or $2(6-d_i)$ then every entry of row $i$ is zero or every entry is two, respectively. In either case A or B just two labels have intermediate row sums. A mixed pair $(1,1)$ could only join those labels, leaving one odd entry in each of their even-sum rows. This is impossible.

Orient $i\to j$ when $t_{ij}=2$. The outdegree and indegree are $a_i/2$ and $6-d_i-a_i/2$, respectively. There is at most one arc on an unordered pair. Enumerating these possibilities gives the following list, with one additional copy of A1 obtained by interchanging 5 and 6. Each token `ij` means $i\to j$.

| Case | Arcs ordered by underlying pair |
| --- | --- |
| A1 | `10 20 30 50 60 21 31 14 51 32 62 34` |
| A2 | `10 20 30 50 60 12 31 51 61 32 24 34` |
| B1 | `01 20 30 40 05 60 21 31 41 61 32 42 35` |

## 2. One corner at a time

For adjacency matrix $A$, set $P=3I-A+J/9$, where $J$ is the all-ones matrix. The relation $A^2=12I-A+2J$ gives $P^2=7P$. For an unordered pair $h$ of lines, choose one vertex other than $p$ on each. Their common neighbour other than $p$ is a corner. The four choices give a group $X_h$. The 21 groups partition the 84 non-neighbours of $p$.

For an arc $i$, now indexed by position in the list, let $b_i$ be the indicator of the nine vertices on its two lines and in $X_i$. Write $v_i=Pb_i$. The vector vanishes on $N[p]$. A pair sharing a grid gives the zero vector. For any two arcs,

$$
\sum_{x\notin N[p]}v_i(x)v_j(x)
= b_i^\top P^2 b_j
=7\sum_{x\in X_i}v_j(x). \tag{1}
$$

For $x\in X_h$ put $r_i=v_i(x)$. The following constraints involve only the single row $r$.

* For $h=i$ we have $r_i=1$. The four corners of an oriented pair have two parallel sides, so each has degree three within its nine vertices.
* For disjoint $h,i$, we have $r_i=1-|N(x)\cap X_i|\in[-3,1]$.
* For one common label, $r_i=-|N(x)\cap X_i|$. If $h$ is a grid pair this is zero, since each vertex of $X_i$ already has its unique grid neighbour on the shared line. For two arcs the value can be nonzero only when the common label is the tail of both or the head of both. In these cases $r_i\in\{-1,0\}$.
* For every label the coordinates on incoming arcs sum to zero, as do those on outgoing arcs.

For the last two assertions, consider the three fibres of the shared line. The corner $x$ has a mate in its own fibre and a match in each of the others. The match in the fibre at $p$ is already specified. One of the two remaining positions goes to $X_h$, leaving at most one for all other groups. An outgoing group consists of inactive vertices with their mates in the same group in both far fibres. An incoming group consists of active vertices, so cannot meet an outgoing group through a matching between fibres. Thus the two kinds of groups have no edges between them. By (1) their vectors are mutually orthogonal. The sum on all incident pairs vanishes by the [nine-vertex identity](patch.md). Hence the two orthogonal partial sums vanish separately. See also [inner products for directed pairs](contraction.md).

## 3. Three integer inequalities

Number arcs from zero in the order of Section 1. Use the triples $(i,j,c)$ in [`CERTIFICATES`](oriented.py) for the corresponding orientation. For $x\in X_h$ set

$$
S_h(r)=\sum_{(i,j,c)} c\bigl(r_i-7[h=i]\bigr)r_j .
$$

The bracket compares underlying pairs. By (1), the sum over all 84 corners must be zero. For each group minimize $S_h$ separately over a single row, obtaining $m_h$. The actual sum is at least $4\sum_h m_h$.

| Case | Nonzero coefficients | Row choices summed over 21 groups | $\sum_h m_h$ | Lower bound |
| --- | ---: | ---: | ---: | ---: |
| A1 | 14 | 82 | 5 | 20 |
| A2 | 5 | 84 | 2 | 8 |
| B1 | 22 | 150 | 1 | 4 |

For instance, A2 uses only $(2,2,1),(3,3,-1),(5,2,-2),(8,4,1),(11,1,-1)$. Its 21 minima in lexicographic pair order `01 02 ... 56` are

$$
(-1,-2,-8,0,5,-2,13,-2,0,-2,5,-3,-2,0,0,4,0,0,-1,-1,-1).
$$

All three lower bounds are positive, contradicting (1). Linear programming helped find the coefficients. Verification just enumerates the short integer ranges of Section 2 and checks each incoming and outgoing sum when its last coordinate is set.

## 4. An independent check without these coefficients

The [C++20 check](incidence/oriented.hpp) generates the directed graphs from their outdegrees and indegrees. For each $h$ it forms all multisets of four rows, grouped by row sum. For a grid pair the sum must be zero by (1) applied to the zero vector. On the other groups these sums are the rows of a symmetric matrix $M$, again by (1).

For any candidate $M$, take the minimum and maximum of the sum of the four products in coordinates $i,j$ separately in each group. The sum of the 21 resulting intervals must contain $7M_{ij}$. Each labelled copy of A1 has three matrices, A2 has one and B1 has fourteen. Every one of the 21 matrices fails at least one interval test.

## 5. Global sum and reproduction

Use the [red-free count](redfree.md), retaining 421 point graph representatives after the [four-line theorem](clique/README.md) and the [upper bound of eleven grids at a vertex](density/README.md). Exclude the two assignments above and check [38 further cases](oriented/bound_shapes.txt) by [deficit enumeration](deficits.md). The [integer tables](oriented/) use

$$
\alpha=100000000,\quad\beta=-792689327,\quad
\eta=14877956,\quad\tau=5853674,\quad Q=\eta+6\tau=\alpha/2.
$$

Writing $g$ for the number of grids, [equation (38)](interval.md) and $D=2(n-2079+9g)$ give $QD>9\alpha g+99\beta$, hence

$$
100000000(n-1293)>99\beta+786\alpha=123756627.
$$

Thus $n>1294.23756627$. Since $3\mid n$, this gives $n\ge1296$. The [six-vertex identities](four.md) imply at least $209286+1296=210582$ induced hexagons and at most $(4158-1296)/3=954$ induced triangular prisms. The existence question remains open.

From this directory run either the Python command or the C++20 check below. Both require the stated structural premises to be checked separately.

```sh
python3 -B oriented.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --oriented
```

| Check | Python | C++20 |
| --- | ---: | ---: |
| Labelled complements for the 38 cases | 750 | 750 |
| Deficit tables / after line tests / after vector tests | 8,741 / 403 / 290 | 8,741 / 403 / 290 |
| Point margin | At least 963 | Minimum 5,430 |
| Templates passing the cell test | 3,081 / 3,570 | 3,081 / 3,570 |
| Minimum grid margin | 652 | 652 |

Python collects 350 cell types from 6,910 labellings and bounds point margins by branch and bound. C++ removes inapplicable representatives before the point check and tests 313,090,791 assignments.
