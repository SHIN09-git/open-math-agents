# Matching the fibre data to the corner tables

[中文](joint.zh.md) · [Index](README.md) · [Code and tables](joint/) · [Earlier bound of 1,326](triads.md) · [Bound of 1,338 in Chinese (PDF)](output/pdf/conway-joint1338-zh.pdf) · [Source and page guide](paper/joint/)

**Theorem.** In an $\operatorname{srg}(99,14,1,2)$ let $n$ count unordered pairs of disjoint triangles joined by exactly two edges. Then

$$
\boxed{n\ge1338.}
$$

The [six-vertex identities](four.md) give at least $209286+n\ge210624$ induced hexagons and at most $(4158-n)/3\le940$ induced triangular prisms. No symmetry is assumed. Existence remains open.

The key is to keep track of where the edges counted in two different calculations land. The matchings on a line prescribe the groups containing two neighbours of each corner. Another line gives a second prescription. Both must be realized by one corner table. At the last step 513 tables let each vertex choose its neighbours separately, but none let the two ends of every edge agree.

## 1. A point inequality

Call a triangle a line and an induced $3\times3$ rook graph a grid. Let $g$ count grids and $d_i$ count those on line $i$. A red line ($d_i=6$) gives $n\ge1350$ by the [twenty-line count](red_cube.md). Assume there is no red line, so $d_i\le4$. We use local grid exclusions without using the global bound $g\le96$.

We follow [Sections 1–4 of the three-line argument](triads.md). Label the lines through $p$ by $0,\ldots,6$. Join two labels when the lines share a grid. The resulting graph $D_p$ has nonedge set $F$, edge count $e_p$ and $m_p$ pairs of disjoint edges. Each of the three points of a base line $i$ has twelve neighbours off the line. These three fibres have six mate pairs apiece and are joined by perfect matchings. Each fibre has $a_i$ inactive points, those outside triangles spanning the three fibres.

For $ij\in F$, let $t_{ij}$ count the endpoints of $j$ other than $p$ that are inactive relative to $i$. Write

$$
\begin{aligned}
\epsilon_{ij}&=t_{ij}+t_{ji}-2\ge0, &
\ell_i(p)&=\sum_{j:ij\in F}\epsilon_{ij}, &
\Delta_p&=\tfrac12\sum_{i\ni p}\ell_i(p),\\
A_p&=\sum_{i\ni p}a_i=42-2e_p+\Delta_p, &
E_i&=\sum_{p\in i}\ell_i(p)=3a_i-2f_i, &
P_p&=\sum_{i\ni p}E_i.
\end{aligned}
$$

Here $a_i=\sum_{j:ij\in F}t_{ij}$. After removing the pairs in the grids on $i$, let $f_i$ count the mate pairs preserved by the three matchings, with multiplicity. In particular $\sum_p A_p=2n$ and $3\mid n$.

Let $r_i=\min(2,d_i)$ and $\chi_i=[d_i=2,\ a_i>4]$. Use $U_p,Q_p,S_p,J_p,W_p,Z_p$ from the [earlier score](triads.md). Thus $U_p$ sums $(a_i-4)_+$ over degree-two lines. The count $Q_p$ is over nonedges with $t_{ij}=t_{ji}=2$ and at least two common neighbours in $D_p$. The terms $S_p,J_p$ account for split mate pairs and unselected pairs from three lines respectively. The fibre and grid corrections are $W_p,Z_p$. Set

$$
\begin{aligned}
K_p&=20P_p+S_p+2J_p+\tfrac{11}{4}W_p+8(\Delta_p-2Q_p)+Z_p,\\
B_p&=64m_p-16\sum_{i\ni p}r_i a_i+8U_p+30\Delta_p-316e_p+2413,\\
R_p&=B_p+K_p .
\end{aligned}
$$

The previous proof gives $R_p\ge0$ and $\sum_pR_p\le316(n-1323)-9$. Section 2 increases $S_p$ to $S'_p$ while preserving the upper bound on the sum. Use primes on $K'_p,R'_p$ after both this change and the following fibre correction.

**When the fibre deduction is needed.** A positive term of $W_p$ on a $(2,4)$ line requires $E_i\ge4$. Indeed, exactly one doubly inactive pair has two links and none has one link. If the remaining two inactive points are mates they have no links, so $E_i=8$. If they belong to two mixed pairs the [four-inactive-point rule](matching.md) for degree two gives $E_i\ge4$. We can therefore omit the entire line's contributions when $E_i<4$. Each retained line still has nonpositive total by the [fibre argument](fibers.md). In the units of $K_p$ this restores 22 for each omitted negative term. The change is pointwise nonnegative, so $R'_p\ge0$.

**Two corrections along lines.** Give weight $w_i=18$ to $(d_i,a_i)=(0,3)$, weight $5$ to $(2,3)$ and zero otherwise. Put

$$
H_p=\sum_{i\ni p}w_i(1-3[\ell_i(p)>0]),\qquad
T_p=\sum_{i\ni p:\,(d_i,a_i)=(2,6)}\tau_i(p).
$$

On a line of positive weight $E_i$ is odd, so at least one of its points has positive $\ell_i(p)$. Hence $\sum_p H_p\le0$. For $(2,6)$ lines use

$$
\tau_i(p)=\begin{cases}
0&E_i=0,\\
13&E_i>0,\ \ell_i(p)=0,\\
-7&\ell_i(p)=1,\\
-26&\ell_i(p)\ge2.
\end{cases}
$$

Now $E_i$ is even. If one incidence has $\ell_i(p)\ge2$, its deduction of 26 covers the other two. Otherwise positive $E_i$ requires exactly two ones and the total is at most $13-7-7=-1$. Hence $\sum_p T_p\le0$. The point inequality to verify is

$$
3(R'_p+H_p+T_p)\ \ge\ 38(30-A_p). \tag{1}
$$

Summing over the 99 points gives

$$
3[316(n-1323)-9]\ge 38(30\cdot99-2n),
\qquad 1024(n-1335)\ge51 .
$$

Thus $n>1335$. As $3\mid n$, the theorem follows.

## 2. An extra loss along a bridge

Each grid crossing selects two pairs counted by $n$. If the pair $\{T,U\}$ is selected $c$ times, its two losses are $r_T-c,r_U-c$. Fix one bridge $py$, on base line $i$. Contract the mate pairs in both fibres and discard components consisting of two parallel edges. Each edge of the remaining even cycles corresponds to a line pair. Each line pair occurs once at each of its two bridges.

For $h=0,1$, call labels of degree at most $h$ low and the others high. Write $s_h(p,y)$ for the original score at the source. Among the split labels, exactly one low or exactly one high earns four, only once even if both hold. Exactly one low and no designated label ($\chi=1$) earns a further $3+h$. The [cycle argument](triads.md) bounds the sum of the two scores by the total value of edges between classes. Each such edge is worth four for a designated high end and $7+h$ otherwise.

Pull the mates at $y$ back to the fibre at $p$. Distinct resulting labels $j,k$ give two line pairs, each comprising the corresponding line $T_j$ or $T_k$ and the original line $U$ at $y$. By [Section 4 of the square argument](density/squares.md),

$$
c(T_j,U)\le\min(2,d_j-[jk\in D_p]).
$$

If $jk\in D_p$ and $d_j=h+1$, this gives $c(T_j,U)\le h$. Count four at this end if designated and $7+h$ otherwise. Apply the same rule to $k$, with multiplicity. Let $F_h(p,y)$ be the sum over all such ends. The new source score is

$$
s'_h(p,y)=\max\{s_h(p,y),\,F_h(p,y)-(7+h)\}.
$$

Sum over both thresholds and all neighbours to obtain $S'_p$.

**No overlap.** Keep the old value on an edge between classes. On a high–high edge pay the above amount for each qualifying end. Low–low edges still pay zero. The new sum covers both old scores, and also both $F_h$ terms together since at most the high end of a mixed edge can qualify. In the mixed choice of scores, use $s_h\le7+h$ for the side using its old score.

At end $T$ allow $8-4\chi_T$ for each threshold $c\le h<r_T$, and similarly for $U$. A mixed edge uses the high end's allowance at that threshold. On a high–high edge each new contribution has $c\le h<r$ and uses its own end's allowance. The old $J_p$ marks can only occur on a positive-degree, undesignated end with $c=0$. Its threshold-zero cost is at most seven, leaving a unit for the mark. Thus [inequalities (3) and (4) of the three-line argument](triads.md) still hold with $S'_p$. This proves the claimed upper bound on the sum.

## 3. Reducing the deficit tables

By the [vertex bound](density/nine.md) we have $e_p\le9$. A nine-edge graph must have an isolated label by the [square search](density/squares.md). Write $z$ for the number of isolated labels. At most $\Delta_p$ weighted lines can have $\ell_i(p)>0$. Indeed, excess one has deficits $(1,2)$ or $(2,1)$, and the side with value two has $a_i\ge4$ by the [small inactive set restriction](deficits.md). Excess two touches at most two lines. Let $n_{26}$ count $(2,6)$ lines here. Each costs at most 26 and at most 13 per unit of incident excess. Thus

$$
\begin{aligned}
H_p&\ge-36\min(z,\Delta_p)-10\max(0,\min(7,\Delta_p)-z),\\
T_p&\ge-26\min(n_{26},\Delta_p).
\end{aligned}
$$

For $e_p\le6$ or $A_p\ge33$ use the [range check](joint/ranges.cpp). Enumerate the 21-bit masks with at most nine edges, maximum degree four, no four-clique and an isolate if there are nine edges. For each distinct sorted degree sequence take $0\le a_i\le2(6-d_i)$ excluding one, sorted within equal degrees and with $\Delta_p\ge0$. For $H_p$ assign the at most $\Delta_p$ affected lines to the largest weights first. Try $R'_p\ge0$. When this does not suffice use [inequality (7) of the three-line argument](triads.md) with the [line bounds](excess.md) $C_i$ and the count $n_{24}$ of $(2,4)$ lines,

$$
\begin{aligned}
K'_p\ge{}&20\max(\sum_i C_i,2\Delta_p)
 -22\min(n_{24},\Delta_p)-2z_0\\
 &+(4+3[U_p=0])\sum_{h=0,1}
 \left(2\max_{d_i\le h}a_i-\sum_{d_i\le h}a_i\right)_+ .
\end{aligned}
$$

Use zero for an empty maximum. Bound the number of negative grid terms by $z_0$, the smaller of $e_p$ and the number of label pairs with $d_i+d_j=e_p+1$. Of the [10,036,874 assignments](joint/ranges.txt), 192,059 need this second test. All satisfy (1).

Sort the labels by $(d_i,a_i)$ with $0\le a_i\le 2(6-d_i)$ and $a_i\ne1$. Generate all labelled complements of the prescribed degrees. Remove four-cliques in $D_p$ and [nonadjacent degree-four labels with a common nonneighbour](double_hits.md). At seven and eight edges remove the 26 subgraphs excluded by the [earlier search](density/linebudget.md), up to relabelling. Those searches only require the specified grids to be present.

The [point program](joint/points.py) uses the preliminary bound, four prior exclusions, 838-row table and full deficit tests of [Section 6 of the three-line argument](triads.md). A lower bound on $K_p$ also bounds $K'_p$ below. For seven to nine edges the only possible negative grid terms are at degree-four pairs when $e_p=7$, costing at most two each.

At a complete deficit table compute $H_p$ exactly. On $(2,6)$ lines with $\ell_i(p)=0$, award 13 only if the [individual line bound](deficits.md) is strictly positive. Use the given deductions elsewhere to get $\underline T_p\le T_p$. If (1) still needs proof, retain the table and its threshold

$$
N=38(30-A_p)-3(B_p+H_p+\underline T_p).
$$

It suffices to show $3K'_p\ge N$ or exclude the table. Relabel only within equal $(d_i,a_i)$, reversing the deficits when the endpoints change order.

| $e_p$ | Labelled graphs over sorted degrees | Assignments sent to enumeration | Complete deficit tables | Pending | Up to relabelling |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 529 | 450 | 61,233 | 57 | 17 |
| 8 | 336 | 7,189 | 718,616 | 262 | 117 |
| 9 | 132 | 7,727 | 460,410 | 200 | 51 |

Each of the [185 records](joint/pending.txt) gives 21 ordered deficit pairs in lexicographic pair order, with two dashes for a grid edge, followed by $N$ and seven $(d_i,a_i)$ labels.

## 4. From deficits to Gram matrices

Choose one endpoint other than $p$ on each of lines $i,j$ and take their common neighbour other than $p$. The four choices form a group $X_{ij}$ of corners. The 21 groups partition the 84 nonneighbours of $p$. Let $M$ be the adjacency matrix of the original graph, $\mathbf J$ the all-ones matrix and $h_e$ the indicator of the union of the two lines and their corner group. From the [corner equations](density/README.md), for $e,f\in F$ we have

$$
\begin{aligned}
v_e&=(3I-M+\mathbf J/9)h_e,\\
\Gamma_{ef}&=h_e^\top v_f=\tfrac17 v_e^\top v_f,\qquad
\sum_{f\ni i}\Gamma_{ef}=0.
\end{aligned}
$$

If $e\notin F$ then $v_e=0$. The integral matrix $\Gamma$ is positive semidefinite. For distinct $e,f$ sharing a label, $\Gamma_{ef}$ is minus the number of edges between the two groups. For disjoint labels it is four minus that number.

Fix base $i$. Call the fibre at $p$ fibre $A$, and the other two $B,C$. There are $r=6-d_i$ pairs left per fibre. Give both members of each pair in $A$ the corresponding label $j$, and give all $2r$ points distinct names. Transport the names along the matchings $AB,AC$. Write $\pi$ for the matching from $B$ to $C$ and $b,c$ for the mate involutions in $B,C$. The four points labelled $j$ in $B,C$ form $X_{ij}$.

By the [three-fibre correspondence](density/gap.md), $\pi$ moves $t_{ij}$ names in pair $j$ of $A$. The number of times $b,c$ preserve that pair is $s_{ij}=2-t_{ji}$. The number of names sent by $\pi$ to their mates in this pair is $\delta_{ij}$, the number of internal diagonals. Thus

$$
L_{ij}=s_{ij}+s_{ji}+\delta_{ij}\le2,\qquad
\delta_{ij}(s_{ij}+s_{ji})=0,\qquad
\Gamma_{ij,ij}=8-2L_{ij}.
\tag{2}
$$

The [matrix program](joint/grams.py) starts with the diagonal. Only for $t_{ij}=t_{ji}=2$ do we need to try $\delta_{ij}=0,1,2$. For a fixed $i$, the multiplicities $-\Gamma_{ij,ik}$ between distinct $j,k$ are sums of three loopless multigraphs.

* In each of $b,c$, label $j$ has degree zero if preserved and two if split. These degrees sum to $2t_{ji}$.
* For $\pi$, exactly $t_{ij}-\delta_{ij}$ edges leave label $j$ for another label, and the same number enter. Ignoring direction gives degree $2(t_{ij}-\delta_{ij})$.

This accounts for every edge between the groups since their corners are in $B,C$. Enumerate the multigraphs by degrees, add and deduplicate. We allow the three summands to be incompatible at this stage.

Eliminate the disjoint entries first using the seven line sums in each row. Split the seven bases into two batches and join them on the residual linear equations. For any free entry try all integers in $[-8,8]$ by Cauchy–Schwarz and the diagonal bound of eight. Substitute back, check divisibility and recheck all row sums. Test positive semidefiniteness by Schur complements at positive pivots, requiring a zero row at a zero diagonal. All elimination and sign checks use integers.

## 5. Keeping the groups of the neighbours

The [line program](joint/lines.py) now enumerates actual triples $(b,c,\pi)$. Choosing the first $t_{ij}$ names of each pair as the moving names only fixes the labelling. Enumerate derangements on the moved names, check diagonal counts and deduct the contributions of $\pi$ to the edge counts. Complete the residual multiplicities and preservation counts using all mate matchings $b,c$.

Every mate pair in all three fibres must satisfy the first two conditions of (2). For a pair in $B$ count the preservations under $BA,BC$, the names fixed by $\pi$ and the names sent to their mates. These give the local $s_{ij},s_{ji},\delta_{ij}$ respectively. When testing $C$, transfer to $B$ by the inverse permutation. In all three fibres the same cyclic direction around the base gives $\pi$.

Preservation counts give $E_i$. The pairs in $b,c$ give the two directed scores from Section 2. Keep the least score per $E_i$ and combine the seven lines by $P_p=\sum_iE_i$. Add $2J_p$ only for $P_p=0$. In this case maximize the number of positive degrees in a triangle of $F$ with all $a_i=2$, taking zero if no such triangle exists. For a line with an originally negative fibre term and $E_i<4$, include the restored 22 in its score. The other corrections are fixed by the deficit table.

| $e_p$ | Integral completions | Positive semidefinite | Requiring corners |
| ---: | ---: | ---: | ---: |
| 7 | 13,880 | 11,359 | 18 |
| 8 | 17,846 | 7,897 | 52 |
| 9 | 25 | 25 | 4 |
| Total | 31,751 | 19,281 | 74 |

For [74 matrices](joint/last.txt) this computation does not yet give $3K'_p\ge N$. Let $u_i$ be $20E_i$ plus both directed scores and any restored amount on the base, let $m_i^*$ be its minimum and put $C_p=\tfrac{11}4W_p+8(\Delta_p-2Q_p)+Z_p$. In any strict counterexample, since $2J_p\ge0$, each base satisfies

$$
u_i-m_i^*\le\left\lfloor\frac{N-1}3\right\rfloor-C_p-\sum_j m_j^* .
\tag{3}
$$

Retain all matchings satisfying (3). For a corner of $X_{ij}$ with name $h$ in $B$, its two neighbours in groups carrying label $i$ have names $b(h)$ in $B$ and $\pi(h)$ in $C$. For a corner in $C$ these names are $c(h)$ and $\pi^{-1}(h)$. Keep only the unordered pair of group indices. The four corners give a multiset of four such pairs. A corner table must match a recorded multiset independently on both bases $i,j$.

## 6. The last 513 tables

For $x\in X_e$ write $Y_x=(v_f(x))_{f\in F}$. By the [moment identities](density/README.md),

$$
\begin{aligned}
Y_x(f)&=\begin{cases}
2-|N(x)\cap X_e| & f=e,\\
1-|e\cap f|-|N(x)\cap X_f| & f\ne e,
\end{cases}\\
\sum_{x\in X_e}Y_x&=\Gamma_{e,*},\qquad
\sum_x Y_x^\top Y_x=7\Gamma,\qquad
\sum_{y\sim x}Y_y=-4Y_x .
\end{aligned}\tag{4}
$$

The group sum is zero for a grid. The centre and fourteen endpoints have zero rows. To recover the number of neighbours in a grid group, use the first formula with a zero coordinate for that group.

The [corner program](joint/corners.cpp) applies the following necessary tests.

1. Each row satisfies seven zero-sum equations. No corner can contribute more than the total edge count to another group. Equal-length columns with inner product equal to plus or minus their squared length are equal or opposite.
2. For $f=ij\in F$ disjoint from $e$, a corner $x\in X_e$ cannot see both ends of a row or column edge of $X_f$. They already share an endpoint. Thus $x$ sees at most $4-s_{ij}-s_{ji}+[s_{ij}=s_{ji}=1]$ points there.
3. For $e=ij\in F$ place the internal edges prescribed by (2). One placement suffices up to reversing row or column labels, allowing every permutation of the four vectors. On base $i$ each corner has one mate and one neighbour across the fibres among groups carrying $i$. Deduct internal edges first. If $t_{ik}=0$, all across edges at $X_{ik}$ are internal, so edges to that group from another group on this base must be mate edges. If $t_{ki}=0$, the mates are internal and external edges on this base must go across. Neither allowance may be exceeded.
4. Pair sums of two rows to enumerate all multisets of four having the prescribed group sum, allowing repeated rows. Check the two multisets of group pairs from Section 5. Use the squared lengths of every column, sum of two columns and difference of two columns. Discard a choice if the minima and maxima from the remaining groups cannot complete the target $7\Gamma$. Branch over every choice of a smallest undecided domain.
5. In a complete table first let each corner choose its neighbours independently by group and test the last equation of (4). Exclude self-loops and neighbours whose reverse demand is zero. Next list for each pair of groups all binary $4\times4$ matrices with the prescribed row and column sums. Within a group use symmetric matrices with zero diagonal. The two ends read the same matrix and its transpose. Delete any option that cannot contribute to a solution at an incident vertex even allowing the other groups to choose freely. Repeat until a contradiction or a fixed point.

| $e_p$ | Matrices | Complete tables | Individual equations pass | Survive shared edges |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 18 | 0 | 0 | 0 |
| 8 | 52 | 20,409 | 0 | 0 |
| 9 | 4 | 94,619 | 513 | 0 |
| Total | 74 | 115,028 | 513 | 0 |

All 513 individual survivors come from matrix 22, corresponding to deficit table 98. A separate [Python check](joint/edges.py) propagates single edges only. At each corner compute the union and intersection of its possible neighbour sets. Require the reverse of every edge in the intersection and forbid the reverse of every edge outside the union. Repeat to contradiction. Vectors are packed using powers of 128. A sum of twelve neighbour vectors plus four times the source has every entry in $[-64,32]$, so its encoding vanishes exactly when the vector does. Use the same restrictions for all vertices in one round. In round one, 446 tables have an edge required at one end and forbidden at the other. After propagating these constraints, each of the other 67 tables has a vertex with no possible choice in round two. This independently checks the final step.

For a [concrete example](joint/example.txt) from matrix 22, order groups lexicographically and rows within each group lexicographically, keeping distinct positions for equal rows. Number the corners from zero. Corner 25 belongs to $X_{12}$ and corner 14 to $X_{04}$. Use the prescribed group counts, disallow self-loops and neighbours with zero reverse demand, and test the vector equation in (4). All 22 choices for corner 25 require corner 14, while none of the 116 choices for corner 14 include corner 25. The example file gives the matrix number followed by the concatenated 84 rows, with four added to each entry to make one digit.

### A direct obstruction in two columns

The final step also has a short test that requires no neighbour search. Take a grid group $X_a$ with $a\notin F$ whose four rows $Y_x$ are individually zero. The vanishing sum of the rows of a grid group alone does not imply this hypothesis.

**Lemma.** Fix such a group and a column $f$. Among the ten groups $X_b$ with $a\cap b=\varnothing$, it is impossible for exactly one group to have nonconstant entries in column $f$.

**Proof.** By (4), each corner of $X_a$ has two neighbours in its own group, none in other groups sharing a label with $a$, and exactly one in each of the ten disjoint groups. Conversely $v_a=0$ since $a$ is a grid. Hence every vertex of each disjoint group also has one neighbour in $X_a$. These ten bipartite graphs are perfect matchings.

Apply the last equation of (4) in coordinate $f$ at the four corners of $X_a$. The right side, both internal neighbours and the neighbours in the original neighbourhood of $p$ contribute zero. If nine groups each contribute a constant, the tenth must give the same contribution at all four corners. The matching uses its four vertices once each, so this group must also be constant. $\square$

A [direct check](joint/flat.py) shows that all 513 tables have four zero rows in each of the grid groups $X_{13}$ and $X_{24}$. In each test below the nine disjoint groups other than the indicated one are individually constant in the chosen column.

| Grid group | Column | Tested group | Values in the example | Nonconstant tables |
| --- | --- | --- | --- | ---: |
| $X_{13}$ | $05$ | $X_{46}$ | $(1,0,-1,0)$ | 489 |
| $X_{24}$ | $06$ | $X_{35}$ | $(1,0,0,-1)$ | 485 |

There are 461 violations of both conditions, 28 of the first alone and 24 of the second alone, covering all 513 tables. In the example, for the first test the nine other groups give one constant $+1$ from $X_{05}$, one constant $-1$ from $X_{25}$ and seven zeros. This would force four zeros on $X_{46}$, contrary to the displayed values. Run `python3 -B joint/flat.py` for the stored example. The full script also verifies the three counts on the regenerated tables.

### Reversing the last two tests

We can also apply the lemma to every complete table before testing any individual neighbour equations. Try every grid group with four zero rows and every nongrid column. Reject a table if exactly one of the ten disjoint groups is nonconstant in that column. Here all coordinates are available, including the two used above.

| Matrix | Complete | Rejected by lemma | Test individually | Left |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 122 | 114 | 8 | 0 |
| 13 | 187 | 187 | 0 | 0 |
| 15 | 10,050 | 10,050 | 0 | 0 |
| 16 | 10,050 | 10,050 | 0 | 0 |
| 22 | 94,619 | 93,514 | 1,105 | 0 |
| Total | 115,028 | 113,915 | 1,113 | 0 |

A [second individual test](joint/grid_first.py) uses tuples of integers directly. For each corner, enumerate the allowed subsets of each group with the required cardinality, excluding the corner itself and vertices with zero reverse demand. Split the groups in two and list all attainable vector sums on each side. Look for one sum from each side adding to $-4Y_x$. Each of the 1,113 tables has at least one corner for which this is impossible. Both orders use the same generation of complete tables. This last check needs no four-by-four blocks, edge propagation or packed vectors.

Thus (1) holds everywhere, proving the theorem. $\square$

## 7. Reproduction

For the inputs from earlier work see the [three-line calculation](triads.md), [vertex bound](density/nine.md), [square search](density/squares.md) and [Sections 4 and 6 of the bound of 96](density/linebudget.md). Run the following from this directory.

```sh
bash joint/run.sh
```

This uses Python 3.10 or later and C++20 with no external mathematics library. It regenerates and compares the [deficit tables](joint/pending.txt), [matrix counts](joint/matrix-counts.txt), [final 74 records](joint/last.txt) and [corner counts](joint/corner-counts.txt). Earlier square searches are separate.

Matrix counts give the deficit-table number, joins on the linear equations, integral completions and positive semidefinite completions. Each final record starts with a table number, deficit word and upper triangle of $\Gamma$. Nonedges are indexed lexicographically from zero. For each base and each incident nonedge, in order, the record then gives the number of allowed multisets and eight group indices per multiset. Corner counts give the table number, search nodes, complete tables, individual survivors and unresolved tables. Record numbers start at one. Tables are counted per input, without deduplication across matrices.
