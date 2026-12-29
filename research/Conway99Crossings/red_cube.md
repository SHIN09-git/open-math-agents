# A red line forces at most 86 grids

[中文](red_cube.zh.md) · [Row counts](red_rows.md) · [The case without red lines](redfree.md) · [Arithmetic checks](red_cube.py) · [Index](README.md)

Let $\Gamma$ be an $\operatorname{srg}(99,14,1,2)$. Call triangles lines and induced $3\times3$ rook graphs grids. Let $g$ count grids, $e_p$ count those containing a vertex $p$, and $d_L$ count those containing a line $L$. Call a line red if $d_L=6$. Let $n$ count unordered pairs of disjoint lines joined by exactly two edges.

**Theorem.** If there is a red line, then

$$
\boxed{g\le86,\qquad n\ge1350.}
$$

Both bounds have a proof by hand. The 60 vertices outside a red line and its neighbourhood split into 20 lines. We put an edge between two of these lines for each grid of a particular form. Each connected component of the resulting graph has at most one cycle, giving at most 20 edges altogether.

Together with the [computer-assisted result in the absence of red lines](redfree.md), this gives **$n\ge1290$** unconditionally. The argument does not require the external computation excluding red lines. It leaves open whether a red line can occur.

## 1. Six prisms and twenty lines

Adjacent vertices have one common neighbour and distinct nonadjacent vertices have two. All common neighbours of any two grid vertices are already in the grid. Hence an outside vertex sees at most one grid vertex. Counting the $9\cdot10=90$ outgoing edges gives exactly one. Here “sees” means “is adjacent to”. Two intersecting lines lie in at most one grid, as in the [basic counts](README.md).

Fix a red line $T$. Removing $T$ from each grid through it leaves six triangular prisms $P_1,\ldots,P_6$. Write $U_i^+,U_i^-$ for the two faces of $P_i$, the two other rows parallel to $T$. Write $\mathcal U$ for the set of twelve rows. These prisms partition the 36 neighbours of $T$ off the line. There are no edges between different prisms, since each vertex in one already sees a vertex of $T$ in the other grid.

Let $R$ consist of the remaining 60 vertices. Each $x\in R$ has exactly one neighbour $c_i(x)$ in each $P_i$. The six neighbours are pairwise nonadjacent. Six of the seven lines through $x$ contain one of them each. The last line lies wholly in $R$. Thus $R$ splits into twenty lines, forming a set $\mathcal B$.

Make a graph $K$ on $\mathcal B$. Join $B,C$ in direction $i$ if they form the rows of a grid with some $U_i^\pm$. The three matching edges from $B$ to $C$ determine their third vertices uniquely, so there is at most one such grid per pair. Conversely, a grid through $U\in\mathcal U$ other than its original grid has its six remaining vertices in $R$. Indeed they see $U$ and lie outside the original grid. Its other two rows therefore belong to $\mathcal B$. Consequently

$$
m=|E(K)|=\sum_{U\in\mathcal U}(d_U-1). \tag{1}
$$

## 2. Six bits for a vertex of a component

For $B\in\mathcal B$ put $S_i(B)=\{c_i(x):x\in B\}$. These neighbours are distinct, since otherwise two adjacent vertices of $B$ would have two common neighbours. Along an edge $BC$ in direction $i$ we have

$$
S_i(B)=S_i(C)=U_i^\pm,\qquad
S_j(C)=P_j\setminus S_j(B)\quad(j\ne i). \tag{2}
$$

Indeed every vertex of $P_j$ misses $U_i^\pm$ and must see exactly one vertex in $B\cup C$.

Choose a reference line $B$ in a component. For any line $C$ in it, write $b_j=0$ when $S_j(C)=S_j(B)$ and $b_j=1$ when the two sets are complementary in $P_j$. For every direction used in the component, both sets in this partition are faces. Use the coordinates

$$
x_i=b_i+\sum_{j=1}^6 b_j\pmod 2.
$$

Since six is even, the inverse is $b_i=x_i+\sum_j x_j$ modulo two. An edge in direction $i$ changes just bit $i$. Let $w$ denote the number of ones in the coordinates of $C$.

**Distance table.** For the reference line $B$ and any row $W$ under consideration put

$$
F(W)=\begin{cases}
4 & W=B,\\
1-e(B,W)& W\cap B=\varnothing,
\end{cases}
$$

where $e(B,W)$ counts edges between the two lines, at most three. For the grid of any edge of $K$ the three row values sum to zero. If $B$ is a row they are $4,-2,-2$. Otherwise each vertex of $B$ sees exactly one vertex of the grid.

When a step in direction $i$ increases weight from $w$ to $w+1$, the initial bit $x_i$ is zero, so $b_i$ has the parity of $w$. At even weight the third row is $S_i(B)$, which has three edges to $B$. At odd weight it is the opposite face, with none. The sums of consecutive values therefore alternate between $2$ and $-1$. Starting at $F(B)=4$ gives

| $w$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $F(C)$ | 4 | $-2$ | 1 | 1 | $-2$ | 4 | $-5$ |

A backward step satisfies the same recurrence. This proves the table along any path from $B$, with no monotonicity requirement.

A distinct line has value between $-2$ and 1. Thus coordinates do not repeat, and weights five and six cannot occur. Weight four would give three matching edges, so $B,C$ form a prism. In the two directions $j$ with bit zero, $S_j(C)=S_j(B)$. Yet unmatched vertices on opposite faces already have two common neighbours inside the prism. Each vertex of $B$ would therefore share two different outside neighbours with its matched vertex of $C$, impossible for adjacent vertices.

At weight one, with the sole bit set in direction $i$, the same matching argument shows that the three common contacts in the face $S_i(B)=S_i(C)$ must correspond to matched pairs. Thus the two lines and that face do form a grid.

Changing the reference translates all coordinates by a fixed vector modulo two. Consequently the Hamming distance between any two vertices of a component is at most three, and distance one gives adjacency.

## 3. Two squares cannot share an edge

Let $\sigma_i(x)=\pm1$ indicate which face of $P_i$ contains $c_i(x)$ for $x\in R$. Each sign occurs 30 times, since every prism vertex has ten neighbours in $R$. For $i\ne j$, equal and unequal signs each occur 30 times. Indeed any prescribed pair of faces gives $3\cdot3$ pairs of vertices. Each pair has two common neighbours, with exactly three pairs having one of them on $T$. This leaves $18-3=15$ occurrences of the prescribed two signs.

**Parity.** Each $x\in R$ has eight neighbours in $R$. Exactly three of them have the same $\sigma_i$ as $x$. To see this, let $x$ see $u$ on face $U$. The unique common neighbour with $u$ lies in $R$. For either of the other two vertices of $U$, one common neighbour is $u$ and the other is in $R$. These three vertices in $R$ are distinct. Thus the eight signs consist of three equal to $\sigma_i(x)$ and five opposite. Their product is always $-1$.

For three different directions $i,j,k$, put $\chi=\sigma_i\sigma_j\sigma_k$. Multiplying the three identities gives

$$
\prod_{y\in R,\ y\sim x}\chi(y)=-1 .
$$

In particular every vertex of $R$ has an odd number of neighbours in $R$ with $\chi=+1$.

**A shared edge.** Suppose two different squares share $AB$ in direction $i$, with other directions $j,k$. Write $C,D$ for the neighbours of $A,B$ in direction $j$, and $E,F$ for their neighbours in direction $k$. Choose face signs so that $A$ has three plus signs. By (2) we have

| Line | $\sigma_i$ | $\sigma_j$ | $\sigma_k$ |
|---|:---:|:---:|:---:|
| $A$ | $+$ | $+$ | $+$ |
| $B$ | $+$ | $-$ | $-$ |
| $C,F$ | $-$ | $+$ | $-$ |
| $D,E$ | $-$ | $-$ | $+$ |

All 18 vertices on these lines have $\chi=+1$.

* Outside the 18, a vertex with $\sigma_i=-1$ sees exactly one vertex of $A\cup B$. If it sees $A$, the grids of $AC,AE$ force it to miss $U_j^+,U_k^+$, giving $\sigma_j=\sigma_k=-1$. If it sees $B$, likewise $\sigma_j=\sigma_k=+1$. This accounts for $30-12=18$ vertices with equal last two signs and $\chi=-1$.
* Put $V=\{x\in R:\sigma_i(x)=+1\}\setminus(A\cup B)$, so $|V|=24$. The preceding 18 vertices and the six on $A,B$ already account for 24 of the 30 equal-sign cases. Exactly six vertices off the six lines have $\chi=+1$, all in $V$. Denote their set by $Y$.

Every $x\in V$ sees $U_i^+$ and misses $A,B$. The grids of $CD,EF$ both have third row $U_i^-$, so $x$ sees one vertex in $C\cup D$ and one in $E\cup F$. Both have $\chi=+1$. Parity forces at least one neighbour in $Y$. Yet each vertex of $Y$ has just three neighbours in $R$ with $\sigma_i=+1$. Counting ordered adjacent pairs gives $24\le3\cdot6$, a contradiction.

## 4. At most one cycle per component

This is immediate when the maximum degree is at most two. Otherwise take a vertex of degree at least three as origin. Identify each coordinate vector with the subset of its nonzero coordinates. The neighbours of the origin are singletons $\{i\}$ for $i\in I$, with $|I|\ge3$. By Section 2 every symmetric difference has size at most three.

* All two-element sets pairwise intersect. If two of them were contained in $I$, each would give a square through the origin, and the squares would share an edge. This contradicts Section 3. Thus at most one two-element set is adjacent to two singletons.
* Every three-element set must contain $I$, or its distance from some singleton would be four. There is therefore at most one, necessarily $I$ itself. Its only possible neighbours are two-element subsets of $I$, so its degree is at most one.

The origin and singletons form a star. Adding the two-element sets closes at most one cycle. Adding a three-element set cannot close another. Summing over components,

$$
m\le|\mathcal B|=20,\qquad S=\sum_{U\in\mathcal U}d_U=12+m\le32. \tag{3}
$$

## 5. Counting grids and line pairs

Write $E(L)=\sum_{p\in L}e_p$. The [row count, Section 1](red_rows.md) gives

$$
\sum_{U\in\mathcal U} E(U)=3g+E(T),\qquad E(U)\le15+3d_U.
$$

Each vertex of $T$ lies in at least six grids. Hence $E(T)\ge18$ and $g\le54+S\le86$. This requires no other restriction on the number or positions of red lines.

Now keep the slack on each row. For a line $L$ let $q(L)$ count prisms with face $L$, and set $a_L=12-q(L)$ and $s_L=q(L)-2d_L\ge0$. Let $\mathcal C$ be the eighteen columns of the six grids with row $T$.

In one such grid take another row $U$. Crossings centred on $U$ must hit two columns, since hitting rows would hit the red line. For a specified tip on $U$, column $L$ can be hit at most $a_L=12-2d_L-s_L$ times, by the [crossing count](double_hits.md). Write $L_j$ for the three columns and $p_j$ for their intersections with $U$. There are $e_{p_j}+1-d_U-d_{L_j}$ crossings at $p_j$. Summing gives

$$
2\big(E(U)+3-3d_U-\sum_jd_{L_j}\big)
\le\sum_j(12-2d_{L_j}-s_{L_j}).
$$

Each column occurs with two rows. Write $r=E(T)-18\ge0$. Summing over the twelve rows gives

$$
\sum_{L\in\mathcal C}s_L
\le180+3S-3g-E(T)
=3(54+S-g)-r\le3(86-g)-r. \tag{4}
$$

The [basic counts](README.md) give a nonnegative local excess at every vertex,

$$
\varepsilon_p=\sum_{L\ni p}a_L-2(21-e_p)=42-2e_p-\sum_{L\ni p}s_L,
\qquad
\sum_p\varepsilon_p=2(n-2079+9g).
$$

The second expression uses $\sum_{L\ni p}d_L=2e_p$. We have $s_T=0$, and the other lines through the three vertices of $T$ are exactly $\mathcal C$. Counting just those three vertices and using (4) and $r\le3(86-g)$ gives

$$
2(n-2079+9g)\ge90-2r-\sum_{L\in\mathcal C}s_L
\ge90-6(86-g).
$$

Thus $n\ge1866-6g\ge1350$. $\square$

## 6. Checks

The optional [standard-library script](red_cube.py) checks the coordinate recurrence, sign counts for two squares sharing an edge, component edge bound and final integer inequalities. Run `python -B red_cube.py`. The proof above is independent of the script.

[Wu and Peng](https://doi.org/10.5281/zenodo.24834119) report a computational exclusion of red lines. Here we only deduce necessary conditions in their presence. The unconditional bound $n\ge1290$ also requires the separate [proof and computation for the red-free case](redfree.md).
