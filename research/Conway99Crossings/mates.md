# Splitting four mate pairs gives at least 1,305 pairs of triangles

[中文](mates.zh.md) · [Chinese supplement (PDF)](output/pdf/conway-odd-zh.pdf) · [107 local cases](mates/bound_shapes.txt) · [Integer data](mates/) · [Python](mates.py) · [C++20](incidence/mates.hpp) · [Index](README.md)

Suppose an $\operatorname{srg}(99,14,1,2)$ exists. Let $n$ count unordered pairs of disjoint triangles with exactly two edges between them. Then

$$
\boxed{n\ge1305.}
$$

A line is a triangle and a grid is an induced $3\times3$ rook graph. If any line is on six grids, the [count on twenty lines](red_cube.md) gives $n\ge1350$. Assume henceforth there is no such red line. We strengthen the [odd excess proof](odd.md) by tracking the mate pairs split by two matchings and comparing vectors on sets of four corners.

## 1. At least six splits among four pairs

Label the seven lines through a vertex $p$ by $0,\ldots,6$. Join two labels in $D_p$ when the lines are on a common grid. Let $F$ be its complement, $d_i$ the degree of $i$ in $D_p$ and $N_F(i)$ its neighbours in $F$.

At the three vertices of line $i$, the twelve neighbours off the line form fibres $A,B,C$, with $A$ at $p$. Within each fibre, adjacent vertices are mates. Each two fibres are joined by a perfect matching. A vertex is inactive if it is on no triangle transversal to the fibres. There are $a_i$ inactive vertices per fibre. A matching preserves a mate pair if it sends it to another mate pair, giving one link. Otherwise it splits the pair. Count only links outside the grids on $i$.

For $j\in N_F(i)$, line $j$ gives a mate pair in $A$. By the [basic counts](README.md) and the [line excess identity](excess.md),

* $x_j=t_{ij}$ counts its inactive members and $y_j=t_{ji}$ counts how many of the two matchings $A\to B,A\to C$ split it.
* $x_j+y_j\ge2$, so the pair has at most $x_j$ links. This applies at every fibre to each pair outside grids.
* If the three matchings have $f$ links outside grids in total, the line excess is $E_i=3a_i-2f$.

**Splitting lemma.** Suppose $d_i=2$. Removing the pairs in the two grids leaves four pairs per fibre. Put $Y=\sum_{j\in N_F(i)}y_j$. If distinct $j,k\in N_F(i)$ satisfy

$$
y_j=1,\qquad y_k=2,\qquad N_F(k)=\{i,j\}, \tag{1}
$$

then $Y\ge6$. At equality, both links from $A$ go to the same fibre.

**Proof.** For $ij\in E(F)$, its four far corners $X_{ij}$ are the images of pair $j$ in $B,C$. Let $b_{ij}$ indicate the union of the two lines and their four corners. Write $v_{ij}=(3I-M+J/9)b_{ij}$ for adjacency matrix $M$ and all-ones matrix $J$. By the [zero sum at each label](patch.md), (1) gives $v_{ik}+v_{jk}=0$. Both vectors are nonpositive on $X_{ij}$. For example, there $v_{ik}$ is minus the number of neighbours in $X_{ik}$ since each corner has one neighbour on line $i$ and none on $k$. Thus there are no edges from $X_{ij}$ to $X_{ik}$.

Take the matching from $A$ that splits $j$. It also splits $k$. Label the images by their original pairs and draw the mate edges on the split labels. This gives a loopless multigraph of degree two. On two or three labels every two are joined, which would give an edge between $X_{ij}$ and $X_{ik}$. Thus the matching splits all four pairs. The other matching also splits $k$, so it splits at least two pairs. The claim follows. $\square$

## 2. Three bounds at six splits

Keep $d_i=2$ and now assume $Y=6$. The two matchings from $A$ give $8-6=2$ links in total. It remains to bound the links between $B,C$. Matchings preserve activity since a transversal triangle already specifies both matching neighbours of an active vertex.

1. **If $a_i=3$ and (1) holds, then $E_i\ge3$.** Say both links go to $B$. A pair with no inactive member has no links, while a pair with two inactive members cannot have a link by the [small inactive set lemma](README.md). Thus each of the two image pairs has one inactive member. Both pairs have used their only possible link. Just one inactive vertex remains available in $B$. Hence at most one further link is possible and $E_i\ge9-2(2+1)=3$.
2. **If $a_i=4$, then $E_i\ge4$.** Preserving all four pairs between $B,C$ would force at least one inactive member per pair on both sides, thus exactly one. No pair could then accept a link from $A$. Preserving three forces preservation of the fourth. At most two are preserved and $E_i\ge12-2(2+2)=4$.
3. **If $a_i=5$ and some $(x_j,y_j)=(2,0)$, then $E_i\ge7$.** Preserving all four pairs between $B,C$ would force exactly one pair with two inactive members on each side. These two pairs are the images of $j$ and would have to match to each other. Write $u,u'$ for pair $j$, with images $b,b'$ and $c,c'$ respectively. Matching $b$ to $c$ would give the transversal triangle $u,b,c$. Matching $b$ to $c'$ would give the nonadjacent vertices $u',b$ three common neighbours $u,b',c'$. Hence at most two pairs are preserved and $E_i\ge15-2(2+2)=7$.

The last two bounds need no assumption (1).

## 3. Cancelling opposite vectors on the other five labels

For $e=ij\in E(F)$ write $v_e=v_{ij}$. By the [nine-vertex identity (21)](patch.md),

$$
v_e=\sum_{\substack{h\in E(F)\\h\cap e=\varnothing}}v_h. \tag{2}
$$

At a label where all incident edges can be oriented by $(t_{ij},t_{ji})=(2,0)$ for $i\to j$, the [incoming and outgoing vectors sum separately to zero and are orthogonal across the two groups](oriented.md). A group of size two gives an opposite pair. Cancel such pairs on the right of (2), using each term at most once. Any cancellation with one of the following outcomes rules out the table.

* **No terms remain.** The vector for each edge of $F$ is [nonzero](deficits.md).
* **Only $v_h$ remains and either $e$ or $h$ has a deficit of one in some direction.** That edge gives the value two at an isolated corner. The other edge has disjoint labels and gives a value at most one there. This works even when the deficit of one occurs only on the right.
* **An orthogonal incoming and outgoing pair remains and $t_{ij}+t_{ji}<4$.** Use $[u,v]=u^\top v/7$. If the four corners span $r$ edges, the nine vertices span $14+r$. Since $(3I-M+J/9)^2=7(3I-M+J/9)$, we have $[v_e,v_e]=8-2r$. When the deficit sum is below four, at least one side is present. This precludes diagonals, so the squared norm is $2(t_{ij}+t_{ji})\le6$. Each directed vector on the right has squared norm four, giving eight for their sum.

For example, write `ijxy` for $i<j$ with $(t_{ij},t_{ji})=(x,y)$. Each row lists all the edges of $F$ for one table.

```text
0102 0211 0302 0411 0502 0602 1220 1302 1502 1602 2302 2411 3420
0102 0202 0302 0402 0502 0602 1202 1320 1402 2302 2502 3422 4602
```

Apply (2) to $34$ in the first row. Cancel $(01,12),(05,15),(06,16)$ at labels $1,5,6$ respectively. This gives $v_{34}=v_{02}$ with a deficit of one only on the right, a contradiction. In the second row apply (2) to $04$ and cancel $v_{23}+v_{25}$. This gives $v_{04}=v_{12}+v_{13}$ with orthogonality at label 1, equating squared norms four and eight.

## 4. From the local table to the whole graph

Use the [deficit enumeration](deficits.md) on the [107 assignments](mates/bound_shapes.txt). Apply the existing line and vector tests. Reject tables with a four-clique in $D_p$, a contradiction in Section 3 or a violation of Section 1, in that order. For each remaining table, let $c_i$ denote the original line bounds, and $h_i$ the bounds from Section 2, zero when inapplicable. Take the larger of

$$
\sum_i\max(c_i,h_i)
$$

and the whole-table bound in [Sections 2–4 of the odd excess proof](odd.md). Now take the minimum over the remaining tables of the same row. The last column records 61 numerical bounds and 46 empty minima, the latter denoted by dashes. Compared with applying just the odd excess proof to these 107 assignments, 27 entries change. For example the rows containing the two examples in Section 3 improve from 2 and 4 to 4 and 12, respectively.

Use the [red-free point and grid tests](redfree.md), retaining the [two directed exclusions](oriented.md) and the [alternating square exclusion](odd.md). Write $e_p=|E(D_p)|$, $m_p$ for the number of disjoint edge pairs in $D_p$, $D_p^*=\sum_i(d_i+a_i)-42$ and $k_p$ for the number of lines with $(d_i,a_i)=(0,3)$. Use the [integer coefficients](mates/bound_coefficients.txt)

$$
\alpha=1000000,\quad\beta=-7848000,\quad B=25170,\quad
\eta=116072,\quad\tau=63988.
$$

Add $13468H_p$ on the left in [point inequality (30)](balance.md), where $H_p=k_p(1-3\,\mathbf1_{\{D_p^*>0\}})$. A marked line has odd total excess, so at least one of its three vertices has $D_p^*>0$. Its three contributions sum to at most $1+1-2=0$.

For instance take `03 03 32 32 36 36 44`, with only $24,35$ missing among the last five labels. Here $e_p=8,m_p=10,D_p^*=0,k_p=2$. By the [cell table](mates/bound_cells.txt) and [line weights](excess.md), using $L_p\ge2\tau$, the point margin is at least

$$
40\cdot25170+4(151989+101319)-20\cdot101010
+2\cdot63988+2\cdot13468-152000=2744.
$$

Let $g$ count all grids. Since $\sum_pH_p\le0$, summing as in [equation (38)](interval.md) gives

$$
Q\cdot2(n-2079+9g)>9\alpha g+99\beta,\qquad
Q=\eta+6\tau=500000.
$$

The terms in $g$ cancel, leaving $1000000(n-1302)>48000$. Since $3\mid n$, this proves $n\ge1305$. By the [six-vertex identities](four.md), there are at least $209286+1305=210591$ induced hexagons and at most $(4158-1305)/3=951$ induced triangular prisms. Existence remains open.

## 5. Reproduction

The [four-line theorem](clique/README.md) and the [vertex bound of 11](density/README.md) have separate checks. Run the following from this directory for the integer part of this note.

```sh
python3 -B mates.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --mates
```

| Check | Python | C++20 |
| --- | ---: | ---: |
| Labelled complements | 902 | 902 |
| Deficit tables / after line tests / after original vector tests | 11,595 / 2,782 / 2,108 | 11,595 / 2,782 / 2,108 |
| Removed successively by clique, cancellation, split count | 1 / 95 / 1,292 | 1 / 95 / 1,292 |
| Surviving tables / of which improved | 720 / 105 | 720 / 105 |
| Point margin | at least 7 | minimum 2,442 |
| Accepted grid templates / total | 3,081 / 3,570 | 3,081 / 3,570 |
| Minimum grid margin | 108 | 108 |

For (2), Python cancels one pair at a time. C++ chooses the surviving terms and checks if all others can be matched into opposite pairs. On the 421 retained point graph representatives Python uses branch and bound and C++ checks 313,090,646 assignments individually. The two checks share integer input files and require no linear programming software.
