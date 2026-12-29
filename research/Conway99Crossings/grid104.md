# At most 104 grids in a putative Conway graph with no red lines

[中文](grid104.zh.md) · [Ten rows of weights](grid104.txt) · [Python](grid104.py) · [C++20](grid104.cpp) · [105 allowing red lines](grid105.md) · [Index](README.md)

**Theorem.** In an $\operatorname{srg}(99,14,1,2)$ call triangles lines and induced $3\times3$ rook graphs grids. Suppose that there is no line on six grids, i.e. no red line. Then the total number of grids satisfies

$$
\boxed{g\le104.}
$$

Consequently 105 grids would force a red line. The proof is independent of the external exclusion of red lines, the four-line theorem and the pointwise bound. It improves on the [shorter argument for 105 with no red lines](double_hits.md). Each repetition involves two blocks of corners. Keeping track of the direction from one block to the other shows why certain diagonals cannot be used together.

## 1. Crossings, tips and repetitions

We recall the ingredients from [Sections 1 and 3 of the basic counts](README.md) and [Sections 1–3 of the repeated-tip argument](double_hits.md).

Two adjacent vertices have one common neighbour, two distinct nonadjacent vertices have two. Each point outside a grid has exactly one neighbour inside it. Two intersecting lines determine at most one grid. On the seven lines through $p$ form the point graph $D_p$ by joining lines in a common grid. The number $d_T$ of grids on a line $T$ is its degree in every $D_p$ with $p\in T$. Degree five is impossible, so in the absence of red lines $0\le d_T\le4$.

**The ends of any nonedge have at most three common neighbours.** Otherwise both have degree four and have a common nonneighbour among the five other vertices, contrary to the [degree-four lemma](double_hits.md). This fact holds even with red lines since a degree-six vertex is on no nonedge.

Write $e_p,m_p,n_2(p)$ for the numbers of edges, unordered pairs of disjoint edges, and vertices of degree two in $D_p$. Then

$$
\sum_p e_p=9g,\qquad
m_p=\binom{e_p}{2}-\sum_{T\ni p}\binom{d_T}{2}.
$$

A pair of disjoint edges gives two grids meeting only at $p$, a crossing. In either grid the four points away from $p$ and its neighbours form a square. There is a perfect matching between the two squares. For each crossing fix a pair of opposite sides mapping to opposite sides. Complete these two sides and their images to lines. This gives four hits. In either grid the lines hit are the two rows or the two columns missing $p$. Corresponding lines in the two grids are disjoint with exactly two edges between them. Each has a tip, the point off the connecting edges. For hits on rows the tips lie in the column of $p$.

Put $u_T=12-2d_T$. With a fixed tip $q\in T$ there are at most $u_T$ possible partner lines. A pair of lines is selected at most twice, with both grids changing for the second selection. Hence there are at most $u_T$ hits with tip $q$ in a given grid, and the total number $h(T,q)$ of such hits is at most $\min(2,d_T)u_T$.

Suppose $d_T=2$. Let $I,J$ be the two neighbours of $T$ in $D_q$. Call $(T,q)$ closed if $I,J$ are adjacent. Let $t_q$ be the number of degree-two vertices with adjacent neighbours in $D_q$.

If $T,U$ with tips $q,p$ are selected twice, the two centres $s,t$ lie one each on $I,J$ and are common neighbours of $p,q$. There are two choices for each centre, and their common neighbour other than $q$ determines $p$. This gives at most four positions for $p$. At each position there are at most two such lines $U$ since another point of $T$ has just two common neighbours with $p$.

A **repetition** occurs when two such lines $U,V$ exist at one position. Count once per triple $(T,q,p)$ with $d_T=2$, and let $b(T,q)$ count the positions with a repetition. There are at most eight first selections and at most $4+b(T,q)$ second selections. Thus

$$
h(T,q)\le12+b(T,q),\qquad 16-h(T,q)\ge4-b(T,q)\ge0. \tag{1}
$$

## 2. A corner cannot serve both as tip and as diagonal endpoint

Label the seven lines through $p$. For a pair of lines $f=ij$ choose a non-$p$ endpoint on each and take their common neighbour other than $p$. The four choices give the four corners of a $2\times2$ array $X_f$ indexed by the chosen endpoints. The arrays partition all 84 nonneighbours of $p$.

Fix a repetition $(T,q,p)$, with $T=\{q,a,b\}$. Write $ps$ for the line on the edge $ps$ and put

$$
f=\{U,V\},\qquad v=\{ps,pt\}.
$$

By [Section 2 of the repeated-tip argument](double_hits.md), $a,b$ form a diagonal of $X_f$ and are adjacent. They see distinct non-$p$ endpoints on $U$ and likewise on $V$. If $f$ were an edge these two diagonal corners would be nonadjacent in the grid. Thus $f$ is a nonedge. We also have $q\in X_v$. At centre $s$ each of $U,V$ occurs in a grid containing $p,s$, and likewise at centre $t$. Thus both members of $v$ are common neighbours of the ends of $f$.

Record the repetition as **$f\to v$**. Each adjacent diagonal determines its triangle $T$ and third vertex $q$ uniquely, so $f$ sends at most two arrows. The pair $(T,q)$ is closed exactly when $v$ is an edge. Indeed $s,t$ are nonadjacent with common neighbours $q,p$. A grid on $I,J$ must contain $p$, and conversely a grid on $ps,pt$ must contain $q$.

**Lemma.** If $f\to v$ with $v$ a nonedge, the tip $q\in X_v$ of this repetition cannot be a diagonal endpoint for any repetition sent by $v$. In particular, a nonedge receiving an arrow sends at most one.

**Proof.** Suppose that $q$ is also an endpoint of the diagonal used by $v\to w$. Let $T'$ be the line on this diagonal, with third vertex $z\in X_w$. Both $f$ and $w$ are two-element subsets of the common neighbours of the ends of $v$. There are at most three such neighbours, so some line $A$ lies in $f\cap w$.

Let $u$ be the non-$p$ endpoint of $A$ adjacent to $z$. It is one centre of the second repetition. The grid $H$ containing $T'$ in the corresponding crossing contains $u$ and $q$, with $p$ on the other side of the crossing. Thus $p$ is outside $H$ and has $u$ as its only neighbour in $H$.

Since $A\in f$, exactly one endpoint $y$ of $ab$ is adjacent to $u$. It is also adjacent to $q$. This puts $y$ in $H$, since an outside point cannot have two neighbours inside. The edge $qy$ now puts the entire line $T$ in $H$.

But $T$ lies on just two grids, the distinct grids used at $s,t$ by the first repetition. Each excludes $p$ and its unique neighbour of $p$ is $s$ or $t$, respectively. Since $A\notin v$, $u$ is neither of these points, a contradiction. The two diagonals of $X_v$ cover all four corners, so at most one remains after excluding the one through $q$. $\square$

## 3. Counting repetitions on seven vertices

At $p$ write $B_p$ for the number of arrows and $B_p^\triangle$ for the number pointing to edges. For a nonedge $f=ij$ set

$$
\mathcal A_f=\binom{N_{D_p}(i)\cap N_{D_p}(j)}{2},
\qquad F_p=\{f\text{ a nonedge}:\mathcal A_f\ne\varnothing\}.
$$

Every nonedge $v\in\mathcal A_f$ belongs to $F_p$ since $f\in\mathcal A_v$. With $E_p$ the edge set of the point graph and $S\subseteq F_p$, define

$$
c_f(S)=
\begin{cases}
8 & \mathcal A_f\cap E_p\ne\varnothing,\\
7 & \mathcal A_f\cap E_p=\varnothing,\ \mathcal A_f\cap S\ne\varnothing,\\
0 & \text{otherwise}.
\end{cases}
$$

Take $S$ to consist of the nonedges actually receiving arrows. The lemma in Section 2 bounds the number of arrows sent by $f$, and $c_f(S)$ bounds the weight of each. Thus

$$
7B_p+B_p^\triangle\le
\Lambda_p=\max_{S\subseteq F_p}\sum_{f\in F_p}
(2-\mathbf 1_{f\in S})c_f(S). \tag{2}
$$

The maximum permits unused targets in $S$ and lets each source choose its best destination independently. Both relaxations are in the direction of an upper bound.

For instance, take edges `01 05 16 25 26 35 36 45 46`. Then $F_p=\{23,24,34,56\}$. The first three pairs can only point to $56$, which can only point back to those three. No arrow can point to an edge. If $56\notin S$ the first three pairs score zero. If $56\in S$, the first three can send at most six arrows in total, reduced by at least one if $56$ sends its one arrow. The choice $S=\{56\}$ attains $6\cdot7=42$ in (2), compared with 56 if one allowed two arrows at every source.

Count unused hits by degree. Write

$$
\begin{aligned}
L_d&=\sum_{T:\,d_T=d}\ \sum_{q\in T}
\big(\min(2,d)u_T-h(T,q)\big)\ge0,\\
\Phi_p&=\sum_{T\ni p}\min(2,d_T)u_T-4m_p,\qquad
\sum_p\Phi_p=L_1+L_2+L_3+L_4 .
\end{aligned} \tag{3}
$$

The equality counts four hits per crossing. Individual $\Phi_p$ can be negative. Use (1) seven times for all degree-two tips, and once more just for the closed ones. Each unused hit is counted at most eight times. Counting repetitions as arrows at the opposite tip $p$ and applying (2) gives

$$
8L_2\ge\sum_p(28n_2(p)+4t_p-7B_p-B_p^\triangle)
\ge\sum_p(28n_2(p)+4t_p-\Lambda_p). \tag{4}
$$

Let $z_1=13,z_2=5,z_3=z_4=0$. Let $h_G(T)$ count hits on $T$ in grid $G$ at all three tips, and put

$$
K_G=\sum_{T\subset G}z_{d_T}(3u_T-h_G(T)).
$$

Allocating $3u_T$ hits to every grid on a line of degree one or two uses exactly the total allowance for that line. By (3) and (4),

$$
\begin{aligned}
\sum_p(13\Phi_p-28n_2(p)-4t_p+\Lambda_p)
&\ge13L_1+5L_2+13L_3+13L_4\\
&\ge13L_1+5L_2=\sum_G K_G.
\end{aligned} \tag{5}
$$

## 4. Two local inequalities and the global sum

Weight each incidence $p\in G$. Let the row and column through $p$ have degrees $i,j$. The corresponding edge of $D_p$ has $k=e_p+1-i-j$ disjoint edges, at most ten on the other five vertices. Use $w(i,j,k)$ in the [table](grid104.txt). Each row lists $\min(i,j),\max(i,j)$ followed by eleven integers for $k=0,\ldots,10$. Summing by point and by grid gives $W_p$ and $W_G$ with $\sum_p W_p=\sum_G W_G$.

Section 5 checks the integer inequalities

$$
265e_p+13\Phi_p-28n_2(p)-4t_p+\Lambda_p-W_p\le2529, \tag{6}
$$

$$
W_G\le K_G. \tag{7}
$$

For example, the point graph in Section 3 has $e_p=9,m_p=19,\Phi_p=20,n_2(p)=5,t_p=0$. Only edge $01$ has nonzero weight, $w(2,2,6)=18$. The left side of (6) is $265\cdot9+13\cdot20-28\cdot5+42-18=2529$.

Summing (6) and applying (5) and (7) gives

$$
99\cdot2529\ge265\cdot9g+\sum_G(K_G-W_G)\ge265\cdot9g.
$$

For $g=105$ the right side would be $250425$, exceeding the left side $250371$ by 54. Hence $g\le104$. $\square$

## 5. Reproducing the checks

### Point graphs

[Python](grid104.py) fixes a nondecreasing degree sequence and [chooses forward neighbours one vertex at a time](double_hits.py). [C++20](grid104.cpp) iterates over all $2^{21}$ edge sets and counts disjoint edges directly for each edge. Both require maximum degree at most four and at most three common neighbours for every nonedge.

In (2) a source with an edge available always has weight limit 8 per arrow. Python therefore restricts $S$ to possible nonedge targets of the remaining sources. Removing other nonedges from $S$ cannot decrease the score. With $a$ sources having an edge available and $b$ sources having only nonedges available, the score for size $s$ is at most $16a+14b-7s$. C++ enumerates the complement $F_p\setminus S$. If a source in this complement scores zero, moving it to $S$ cannot decrease the score, so such complements can be skipped.

There are 11,133 point graphs with the degree order fixed. Restoring the labels by degree multiplicities gives 1,021,888 graphs, of which 10,500 attain equality in (6).

### Grids

Write $\alpha_i,\beta_j$ for the row and column degrees, $1\le i,j\le3$. Of the crossings involving this grid centred at position $i,j$, let $x_{ij}$ hit the other two rows and $y_{ij}$ the other two columns. Thus $x_{ij}+y_{ij}=k\le10$. The limit for a specified tip in a specified grid gives

$$
\sum_{h\ne i}x_{hj}\le12-2\alpha_i,\qquad
\sum_{b\ne j}y_{ib}\le12-2\beta_j. \tag{8}
$$

For example, all crossings counted on the left hit row $i$ at the tip in column $j$. Put $\ell_i=\sum_{h\ne i}z_{\alpha_h}$ and $r_j=\sum_{b\ne j}z_{\beta_b}$. Moving the hit counts to the left makes (7) equivalent to

$$
\sum_{i,j}\big(w(\alpha_i,\beta_j,x_{ij}+y_{ij})
+\ell_i x_{ij}+r_j y_{ij}\big)
\le3\sum_{T\subset G}z_{d_T}u_T. \tag{9}
$$

The column bound retains the first set of inequalities in (8). To use some of the second set, take $\lambda=2$ if both multisets of degrees are $\{2,2,3\}$, and $\lambda=0$ otherwise. For each position with $\alpha_i=\beta_j=2$ add the nonnegative quantity $\lambda(8-\sum_{b\ne j}y_{ib})$ to the left of (9). If $m_R,m_C$ count rows and columns of degree two, this adds a constant $8\lambda m_Rm_C$ and replaces the coefficient of $y_{ij}$ by

$$
r'_{ij}=r_j-\lambda\mathbf1_{\alpha_i=2}(m_C-\mathbf1_{\beta_j=2}).
$$

Now maximize separately in each column. First compute, for $x=0,\ldots,10$ and integral $y$,

$$
F_{ij}(x)=\ell_i x+\max_{0\le y\le10-x}
\big(w(\alpha_i,\beta_j,x+y)+r'_{ij}y\big).
$$

In column $j$ maximize $\sum_i F_{ij}(x_i)$ over triples of integers $0\le x_i\le10$ satisfying the first set of inequalities in (8). Sum the three column bounds and the constant. Transpose, repeat, and take the smaller upper bound. For degrees $223$ on both sides the unadjusted column bound is 500. Using the cross-column constraints before maximizing gives 472, below the right side of 480.

Python checks 210 patterns up to permutations on either side and transposition, enumerating triples directly. C++ checks $4^6=4096$ ordered assignments. It fixes the first two entries, calculates the cap for the third and looks up a prefix maximum. There are 30 patterns and 304 ordered assignments tight in the upper bound. Tightness here implies no claim of realizability.

### Commands

Optimization was used to find the weights. Verification reads only the ten rows of integers. Each route needs only its standard library. Run in this directory.

```sh
python3 -B grid104.py
g++ -std=c++20 -O3 -Wall -Wextra -pedantic grid104.cpp -o check104
./check104
```

With `--slacks`, `B` is the distribution of $\Lambda_p$ in (2), and `P` and `G` give right minus left in (6) and the grid bound, all with labels. The two implementations give 37, 220 and 109 rows respectively, 366 rows in total, identical byte for byte. The programs verify the finite checks for (6) and (7). Equations (1)–(5) have written proofs.

```sh
python3 -B grid104.py --slacks | grep -E '^[BPG] ' > python.slacks
./check104 --slacks | grep -E '^[BPG] ' > cpp.slacks
cmp python.slacks cpp.slacks
wc -l python.slacks
```
