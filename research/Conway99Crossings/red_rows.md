# At most 102 grids with a red line and at most 90 with a parallel red pair

[中文](red_rows.zh.md) · [Colouring](colour.md) · [Prism vectors](parallel.md) · [Basic counts](README.md) · [Small checks](red_rows.py)

Suppose that an $\operatorname{srg}(99,14,1,2)$ exists. Call triangles lines and induced $3\times3$ rook graphs grids. Let $g$ count grids, $e_p$ count those containing a point $p$, and $d_T$ count those containing a line $T$. A line is red if $d_T=6$. Let $n$ count unordered pairs of disjoint lines with exactly two edges between them.

**Theorem.** Each row of the table assumes the indicated configuration occurs somewhere. A ruling consists of the three rows or the three columns of one grid.

| Configuration | Upper bound on $g$ |
| --- | ---: |
| A red line | 102 |
| Two red lines parallel in a grid | 90 |
| A ruling with exactly two red lines | 87 |
| A ruling with all three lines red | 90 |

In particular, $g\ge103$ precludes red lines. A ruling with exactly two red lines implies $n\ge2079-9g\ge1296$ by the [basic count](README.md).

The proof uses no external exclusion of red lines, four-line theorem or weight tables. For a parallel red pair, each line gives five prisms. We show that the table of matchings between the two families admits at most one rectangle in which a triangle of the third colour can be used twice.

## 1. A row sum next to a red line

An outside point has exactly one neighbour in a grid. Two intersecting lines determine at most one grid, and degree five is impossible. The point graph $D_p$ joins the seven lines on $p$ when they share a grid. It has $e_p$ edges, and each line has degree $d_T$ there. We use two facts from [crossing counts](double_hits.md).

* If $U,V$ are the row and column of $G$ at $p$, the number of grids intersecting $G$ in just $p$ is $k_p=e_p+1-d_U-d_V$. These are the edges of $D_p$ disjoint from $UV$.
* Each such crossing hits either the other two rows or the other two columns of $G$. In the latter case the tips lie on the row through $p$. At a given grid, line $V$ and tip there are at most $12-2d_V$ hits. A red line cannot be hit.

Write $E(U)=\sum_{p\in U} e_p$. Suppose $T$ is a red row in $G$. Take either other row $U$ and denote the columns by $V_1,V_2,V_3$. Crossings centred on $U$ must hit columns, since row hits would hit $T$. Each uses two column tips, each fixed at the intersection with $U$. Hence

$$
2\sum_{p\in U} k_p\le\sum_{j=1}^3(12-2d_{V_j}),\qquad
E(U)=3d_U-3+\sum_j d_{V_j}+\sum_{p\in U} k_p
\le 3d_U+15. \tag{1}
$$

Fix a red line $T$. Its six grids each supply two other rows parallel to it. The twelve lines of this set $\mathcal U_T$ partition the 36 neighbours of $T$ outside $T$. The per-line count in [identity (17)](incidence.md) gives

$$
3g+E(T)=\sum_{U\in\mathcal U_T} E(U).
$$

Indeed $\sum_{q\sim p}e_q=g+3e_p$ since a grid through $p$ contains four neighbours of $p$, every other grid one. Sum over $p\in T$ and subtract $2E(T)$. As $E(T)\ge18$,

$$
\boxed{g\le54+\sum_{U\in\mathcal U_T} d_U.} \tag{2}
$$

If no red line is parallel to $T$ in a grid, every $d_U\le4$ and $g\le102$. Equality requires $e_p=6$ at all three points of $T$ and degree four on all twelve lines.

## 2. A table for two parallel red lines

Let the rows of $Q$ be $T_0,T_1,T_2$ with the first two red, and put $d=d_{T_2}$. Give the rows colours $0,1,2$ respectively and each outside point the colour of its unique neighbour in $Q$. By the [colouring lemma](colour.md), every line is monochromatic or rainbow, and every $T_a$ has zero inactive points.

For each colour, the 30 points outside $Q$ split into three groups of ten by their neighbour on the base line. Within each group there is a mate matching and between any two groups a perfect matching. Zero inactivity means triangles spanning the three groups cover every point. Thus each colour has ten pairwise disjoint exterior monochromatic triangles, called faces, each meeting every group. Two faces of the same colour joined by three edges form a prism under the mate matching and a grid with the base line. The converse also holds. Colour 2 therefore has $d-1$ such pairs of faces.

Colours 0 and 1 each have five prisms, denoted by $P_i$ and $B_j$ respectively, $1\le i,j\le5$. Distinct prisms of one colour have no edges between them. An exterior point of another colour sees exactly one point in each prism, since its unique neighbour in the corresponding grid is off the base line. In particular $P_i,B_j$ are joined by a perfect matching. Mark position $(i,j)$ if it maps one whole face onto a face. It then does this for the other face too.

Let $N$ count grids whose rows are exterior faces of three different colours. For a face $W$ of $P_i$, every grid containing $W$ except its original grid through $T_0$ is counted by $N$. At each point of $W$ the two monochromatic lines are the row and column of the original grid. A different grid through $W$ must have rainbow columns. Its other rows use only colours 1 and 2, so each is monochromatic. They are exterior since each point of $W$ sees only its own colour in $Q$. Thus the ten colour-0 face degrees sum to $10+N$, and (2) gives

$$
g\le54+6+d+(10+N)=70+d+N. \tag{3}
$$

Every grid counted in $N$ uses a marked position $(i,j)$. The position and the chosen face of $P_i$ determine the face of $B_j$, all three matching edges, and the unique third point on each of them. Hence each position supplies at most two grids.

## 3. At most one marked rectangle

Give the two faces of each $P_i,B_j$ arbitrary opposite signs. Let $f_D$ take values $1,-1$ on the two faces of prism $D$ and zero elsewhere. Write $A$ for the adjacency matrix and $J$ for the all-ones matrix. Using $A^2+A=12I+2J$, put

$$
M=3I-A+J/9,\qquad M^2=7M,\qquad
u_i=M f_{P_i}/\sqrt{84},\quad v_j=M f_{B_j}/\sqrt{84}.
$$

As in the [prism lemma, Section 2](parallel.md), the $u_i$ form an orthonormal set, as do the $v_j$. The internal prism adjacency has eigenvalue 1 on the face difference. Thus $f_D^\top M f_D=12$. Between colours,

$$
\langle u_i,v_j\rangle=-f_{P_i}^{\top} A f_{B_j}/12.
$$

At a marked position this is $-\epsilon_{ij}/2$, with $\epsilon_{ij}=1$ for sign preservation and $-1$ for reversal. At other positions it is $\pm1/6$.

Each exterior colour-2 point $z$ sees one point in each $P_i,B_j$. Call their signs $s_i(z),t_j(z)$. These ten neighbours pair up along the five rainbow lines on $z$, giving a permutation $\pi_z$. Put $Z_{ij}=\{z:\pi_z(i)=j\}$. The six matching edges between $P_i,B_j$ extend to triangles with distinct exterior third points of colour 2, hence $|Z_{ij}|=6$.

**Sign identity.** At every marked position,

$$
s_i(z)t_j(z)=\epsilon_{ij}\big(2\mathbf1_{z\in Z_{ij}}-1\big). \tag{4}
$$

Set $f=f_{P_i},h=f_{B_j}$. Both $Af,Ah$ vanish on $Q$, since each face has one point in each base column. On colour 0 we have $Af=f$, and on colour 1 we have $Ah=h$. The combined contribution of these two colours to $(Af)^\top Ah$ is $2f^\top Ah$. By $A^2+A=12I+2J$ the total is $-f^\top Ah$. Therefore

$$
\sum_z s_i(z)t_j(z)=-3f^\top Ah=-18\epsilon_{ij}.
$$

The six terms in $Z_{ij}$ equal $\epsilon_{ij}$, forcing each of the other 24 to equal $-\epsilon_{ij}$.

**Rectangles.** Suppose two rows and two columns give four marked positions. Multiply (4) at these four positions for fixed $z$. The left side is 1. The four sets have total size 24 counted with multiplicities, so some $z$ among the 30 lies in none. Thus the four $\epsilon_{ij}$ have positive product. Apply (4) again. Every $z$ occurs an even number of times. Since $\pi_z$ is a permutation, it occurs either zero times or twice on a diagonal. Opposite positions therefore have equal sets $Z_{ij}$, and the union contains exactly twelve points.

**The rectangle is isolated in its rows and columns.** Switch face signs to make all four signs positive. Label the rows and columns 1 and 2. The four inner products are $-1/2$, so $\|u_1+u_2+v_1+v_2\|^2=0$. Every outside column $j$ satisfies $\langle u_1+u_2,v_j\rangle=0$. If either of its first two positions is marked, both are. Yet a fully marked $2\times3$ subtable is impossible. Choose $z$ in the set of one of its positions. The two rectangles through that position force $\pi_z$ to take two distinct values in the other row. Interchange rows and columns to conclude isolation.

Two rectangles would have disjoint rows and disjoint columns. Whenever $\pi_z$ uses two positions in the first rectangle it must also use two in the second. Otherwise the two rows in the second could only map to the one remaining column. Hence the remaining row maps to the remaining column for all twelve points in the first union, contradicting $|Z_{ij}|=6$. There is at most one rectangle.

## 4. At most four of the ten third-colour faces can be used twice

For an exterior face $W$ of colour $a$, define

$$
w(W)=M(2\mathbf1_W+\mathbf1_{T_a})/\sqrt{84}.
$$

We have $M\mathbf1_G=0$ for every grid $G$, by the internal and external neighbour counts four and one. Thus the two faces in a prism give the two signs of the prism vector. For distinct faces $W,W'$ of the same colour, expansion gives

$$
\|w(W)\|=1,\qquad
\langle w(W),w(W')\rangle=-e(W,W')/3, \tag{5}
$$

where $e(W,W')$ counts edges between them. Indeed $\mathbf1_W^\top M\mathbf1_W=4$, $\mathbf1_W^\top M\mathbf1_{T_a}=-2$ and $\mathbf1_W^\top M\mathbf1_{W'}=1-e(W,W')$. Three faces forming a grid counted by $N$ have vectors summing to zero, since $M$ annihilates that grid and $Q$.

Suppose a colour-2 face $C$ occurs in two such grids. Write $u,v$ and $u',v'$ for the colour-0 and colour-1 face vectors of the two grids. Their row indices differ, as do their column indices. Otherwise the unique neighbours of $C$ in the shared prism would already fix the corresponding face and the grid. Thus $u\perp u'$ and $v\perp v'$, giving

$$
u+v=u'+v'=-w(C),\qquad
1=\langle u,v'\rangle+\langle v,u'\rangle.
$$

Each summand is at most $1/2$, so both equal $1/2$. Both cross positions must be marked. Hence a repeat uses a diagonal of a marked rectangle. There is at most one such rectangle, so no face occurs three times. Each of the four positions supplies at most two grids. At most four faces can occur twice. This gives

$$
N\le10+4=14,\qquad g\le84+d\le90.
$$

## 5. Exactly two red lines in the ruling

If $d\le3$ then already $g\le87$. It remains to consider $d=4$. Three pairs of the ten colour-2 faces form prisms. On the remaining four faces the three base groups each give a mate matching. These matchings are pairwise distinct. Indeed, perfect matchings on four vertices sharing an edge coincide. A link in all three would give another prism. A link in exactly two would give a [grid minus one edge](README.md) on those two faces and $T_2$, which is impossible. Thus every two of the remaining four faces share one link and have inner product $-1/3$.

Suppose $N=14$. The four repeated faces exhaust the eight available places in the marked rectangle. Each position gives two grids, using opposite colour-0 face vectors and opposite colour-1 face vectors. Hence their colour-2 vectors are opposite too, forming a prism by (5). All four unpaired faces must then occur in the three rows outside the rectangle.

No two can use the same row. We have ruled out the same position. With distinct columns, their two vectors are $-u-v$ and $-\sigma u-v'$ with $\sigma=\pm1$, $v\perp v'$ and $\langle u,v\rangle=\langle\sigma u,v'\rangle=-1/2$. Their inner product would be $\sigma-\sigma/2-\sigma/2=0$, a contradiction. Thus $N\le13$ and $g\le70+4+13=87$. $\square$

[The check script](red_rows.py) verifies the row arithmetic, the permutation constraints on rectangles and the final counts. No computation is needed in the proof.
