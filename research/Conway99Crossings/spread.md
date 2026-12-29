# At least 34 lines in at most two grids and ten prisms

[中文](spread.zh.md) · [Pointwise cover](density/cover.md) · [Transverse partners](partners.md) · [Basic counts](README.md) · [Python](spread.py) · [C++20](spread.cpp)

In an $\operatorname{srg}(99,14,1,2)$ call triangles lines and induced $3\times3$ rook graphs grids. Let $d_I$ count grids on $I$ and $q(I)$ count triangular prisms with face $I$. Put

$$
\mathcal L=\{I:d_I\le2,\ q(I)\le10\}.
$$

**Theorem.** $|\mathcal L|\ge34$. In particular some vertex is on at least two of these lines.

The [covering theorem](density/cover.md) gives at least one such line through every vertex. It remains to exclude equality at 33, when the lines form a spread, a partition of the vertices. We count line pairs selected at grid intersections, then follow mate pairs along a line to constrain that count. The exclusion below can be checked by hand. The covering theorem itself uses a corner enumeration.

## 1. Suppose the 33 lines partition the vertices

Two disjoint lines are partners if they are joined by three edges. Call a line transverse if $q(I)=12$. The value eleven is impossible since $q(I)$ counts fixed points of a permutation of twelve objects. Call lines with $d_I\ge3$ high. The remaining lines belong either to $\mathcal L$ or to the set $\mathcal T$ of transverse lines of degree at most two.

**All transverse lines are pairwise disjoint under our assumption.** We use the intersecting-transversals argument of [Wu and Peng](https://doi.org/10.5281/zenodo.24834119). Two intersecting transverse lines [lie in a grid](density/cover.md). Choose a vertex $p$ in it off both lines. If another grid met it in $p$ alone, the [crossing construction](README.md) would select two parallel lines of the first grid off $p$, each paired with a line joined to it by exactly two edges. One of the two selected lines must be one of the original transverse lines, [which has no such pairing](partners.md). Hence no two of the other five lines through $p$ lie together in a grid. All five have degree at most two and at most one is transverse. This gives at least four members of $\mathcal L$ through $p$, a contradiction.

Of the seven lines at a vertex $p$, exactly one is $L\in\mathcal L$ of degree $\ell=d_L$. At most one is $T\in\mathcal T$. Put $b_p=[T\text{ exists}]$ and write $t=d_T$ when present. All others are high. In the point graph $D_p$ two lines through $p$ are adjacent if they span a grid. The degrees are the $d_I$. Let $e_p$ count edges and $m_p$ count disjoint pairs of edges. Brackets denote indicators.

## 2. An extra deduction from the crossing count

Write $a_I=12-q(I)$, $u_I=12-2d_I$ and $s_I=q(I)-2d_I=u_I-a_I$. Each grid on $I$ gives two partners parallel to $I$, so $s_I$ counts the remaining partners. We use three facts from the [basic counts](README.md).

1. Exactly $3a_I$ disjoint lines have two edges to $I$. Each uses two inactive vertices in the external neighbourhood of $I$, meaning vertices on no partner of $I$. There are $3a_I$ inactive vertices.
2. Each pair of grids meeting in $p$ alone selects two such pairs of lines, giving four line occurrences. In total there are $4\sum_p m_p$ occurrences.
3. Each pair of lines is selected at most twice, with a change of grid on both sides for a repeat. The side of line $I$ therefore contributes at most $3\min(2,d_I)a_I$ occurrences.

For fixed $L\in\mathcal L$, at most $3a_L/2$ of its $3a_L$ pairings can be with other members of $\mathcal L$, since they are disjoint and each uses two inactive vertices. At least $3a_L/2$ must be with high lines, since transverse lines have no such pairings. On the high side each of those pairings allowed two occurrences, but now permits at most $\ell$. This deduction is made at most once on the high side of each pair as $L$ varies.

Distribute the terms for a line equally over its three vertices. The coefficient of $a_L$ per vertex falls from $\ell$ to $\ell-(2-\ell)/2$. Set

$$
V_p=\frac{3\ell-2}{2}u_L+2\sum_{J\ni p,\ d_J\ge3}u_J-4m_p,
\qquad S=\sum_p\sum_{J\ni p,\ d_J\ge3}s_J.
$$

A transverse line has $a_T=0$. Substituting $a_I=u_I-s_I$ and dropping the nonpositive terms in $s_L$ for $\ell=1,2$ gives

$$
0\le\sum_p\bigl(8V_p+8[\ell=0]s_L\bigr)-16S . \tag{1}
$$

## 3. Following mate pairs along a line

At a fixed line $J$ its three vertices give three branches in its external neighbourhood. Each branch has twelve vertices in six mate pairs representing the six other lines through the base vertex. Between any two branches is a perfect matching. Each grid on $J$ uses one mate pair in each branch. Delete those pairs. Each branch still has $k=6-d_J$ pairs corresponding to non-neighbours of $J$ in the point graph. The branch matchings remain perfect.

Make each remaining mate pair a vertex, called a position, of a tripartite graph $P_J$. Join two positions if the matching between their branches maps one pair onto the other.

* Any two parts induce a partial matching. Its size cannot be $k-1$, since the remaining pair would be preserved as well.
* There is no triangle in $P_J$. If three pairs correspond all the way around, the matching either fixes each of the two vertices, giving another grid, or interchanges them, inducing a $K_{3,3}$ on the six vertices, contrary to the common-neighbour bound.
* Every edge of $P_J$ connects lines which are partners. For the base vertices $p,q$ the three links are $pq$ and the two matching edges. The lines are disjoint since they meet $J$ in different points and differ from $J$.

Let $c_{J,I}$ be the degree of the position for $I$ in $P_J$. This counts the matchings at $J$ preserving the pair for $I$. By [the two kinds of square edges](README.md), it also counts the vertices of $J$ off the base vertex that are active relative to $I$. Indeed their images in the other two branches at $I$ are exactly the images of the pair for $I$ under the corresponding matching at $J$. Consequently at $p\in I$,

$$
s_I=\sum_{J\ne I,\ J\text{ nonadjacent to }I\text{ in }D_p}c_{J,I} . \tag{2}
$$

If $T\in\mathcal T$ is nonadjacent to $J$ in the point graph, then $c_{J,T}=2$ and $c_{T,J}=0$. The second equality uses the [missing-edge lemma](README.md), which leaves at most two square edges off a grid. Mark the position of such a line in $P_J$ with **T**. It must be matched to both other parts.

## 4. Two bounds on the same incidences

Put $h_p=[b_p=1\text{ and }(\ell=0\text{ or }t=0)]$. In this case $T$ certainly has a position in $P_L$. Define

* $Z$ as the sum of degrees of high-line positions in all $P_L$ with $L\in\mathcal L$.
* $R$ as twice the number of edges with both ends marked T in all $P_J$ with $d_J\ge3$.

For a fixed $L$, all unmarked positions in $P_L$ are high since the lines of $\mathcal L$ are disjoint. If $r$ positions are marked, $r\le3$. The number $f$ of edges between them is at most $0,0,1,2$ for $r=0,1,2,3$ respectively, using triangle-freeness in the last case. Hence $L$ contributes at least $2r-2f\ge2r/3$ to $Z$. Summing gives $Z\ge(2/3)\sum_p h_p$.

Now count all edges with both ends marked T across all $P_J$. A line in $\mathcal T$ has at most [two transverse partners](partners.md). For each partner the three links each determine at most one $J$, the unique line on that link. Counting both ends gives at most $6|\mathcal T|=2\sum_p b_p$. Thus the sum of $2f$ over all $L$ is at most $2\sum_p b_p-R$, so $Z\ge2\sum_p h_p-2\sum_p b_p+R$. Multiply the first estimate by nine and the second by seven to obtain

$$
16Z\ge20\sum_p h_p-14\sum_p b_p+7R . \tag{3}
$$

## 5. Weights on a high line

Classify a vertex as B if $\ell>0$, X if $T$ exists and $\ell=t=0$, and N in the remaining cases with $\ell=0$. Use $X_p,N_p$ for the last two indicators.

Fix a high line $J$. For $d_J=6$ all parts are empty and the weight is zero. Degree five is impossible. For $d_J=3,4$ each part has three or two positions. Leave any T mark in place. Choose one **reserved position** per part.

* At N and X vertices reserve $L$, which is present since $\ell=0$.
* At B vertices reserve $L$ if present. Otherwise reserve any unmarked position.

All other positions, called ordinary, represent high lines. Weight the ends of each edge separately. An ordinary end costs 16, a marked end zero, and a reserved end has weight $w=0,-8,-6$ for B, N, X respectively. Add 14 for an edge between marked positions and 7 for one between a marked position and a reserved N position. Let $W_J$ be the sum of edge weights in $P_J$.

Let $C$ be the sum of degrees of ordinary positions. By (2), $S\ge C+Z$. At each N or X vertex the reserved degrees over all high lines sum to $s_L$, since $c_{T,L}=0$. At X vertices $s_L\le8$ because $T,L$ span no grid and $a_T=0$, so [the two-line deficit bound](README.md) gives $a_L\ge4$.

At an N vertex at most four edges join the reserved position to a marked one across all high lines. They give transverse partners of $L$. No partner is counted twice at this vertex, since it has only one link to this vertex of $L$. [Any line has at most four transverse partners](partners.md). Hence

$$
\sum_{d_J\ge3} W_J
\le16C+7R-8\sum_p N_ps_L-6\sum_p X_ps_L+28\sum_p N_p .
$$

Combine with (1) and (3), using $2s_L\le16$ at X vertices. This yields

$$
\sum_{d_J\ge3} W_J
\le \sum_p(8V_p+14b_p-20h_p+28N_p+16X_p). \tag{4}
$$

## 6. Lower bound from the three parts on a high line

Assign $P(J,p)$ from the table. A positive part has a marked position, a negative part does not. An X part is always positive.

| $d_J$ | $\mathrm B^-$ | $\mathrm N^-$ | $\mathrm B^+$ | $\mathrm N^+$ | $\mathrm X^+$ |
|---|---:|---:|---:|---:|---:|
| 3 | $-10$ | $-11$ | $20$ | $12$ | $14$ |
| 4 | $0$ | $0$ | $0$ | $-2$ | $-12$ |
| 6 | $0$ | $0$ | $0$ | $0$ | $0$ |

**Claim.** On every high line,

$$
W_J\ge\sum_{p\in J}P(J,p). \tag{5}
$$

Degree six is immediate. In degree four the matching between two parts is empty or full. With a negative part a full matching has an ordinary end worth 16, covering both reserved ends. For two positive parts put $v_i=w_i+7[i\text{ has type N}]$. Swapping marked and reserved positions costs $v_i+v_j$, while matching the marked positions to each other costs $w_i+w_j+14\ge v_i+v_j$. Each $v_i\le0$ is used at most twice. The positive columns in the degree-four row are precisely $2v_i$, proving (5) in this case.

In degree three, between any two parts there are zero, one or three edges. For a negative part let $n_i=[i\text{ has type N}]$. The table gives $20+w_i$ for a positive part and $-10-n_i$ for a negative part. The following estimates follow from the edge costs.

* Two negative parts contribute at least $w_i+w_j$, and at least zero if their reserved positions are not joined.
* A positive part and a negative part $i$ contribute at least $-n_i$, and at least 16 if the mark does not meet the reserved position. A full matching has three ordinary ends and contributes at least 32 after the two reserved ends.
* Between two positive parts a single edge must join their marks and costs 14. A full matching costs at least $32+w_i+w_j\ge16$.

Consider the number of positive parts.

**Zero.** The three reserved positions cannot be pairwise joined. At most two pairs of parts can have negative cost. With $0,1,2,3$ parts of type N the lower bounds are $0,-16,-24,-32$ respectively, sufficient for the table.

**One.** Let the negative parts be $i,j$. If their reserved positions are not joined, the sum is at least $-n_i-n_j$. Otherwise the mark must miss at least one of those reserved positions and $w_i+w_j\ge-16$ gives the same bound. The sum of table entries is at most $-n_i-n_j$.

**Two.** Let the positive parts be $i,j$ and write $n$ for the N indicator of the negative part. A full matching between the positive parts gives a total of at least $32+w_i+w_j-2n$. Otherwise the two marks are joined and cannot both meet the reserved position of the negative part. The sum is then at least $14+16-n$. Both bounds are at least the table sum $30+w_i+w_j-n$.

**Three.** At least one pair $i,j$ has a full matching, since otherwise the three marks form a triangle. The sum is at least $32+w_i+w_j+28\ge60+\sum w_i$, completing (5).

## 7. A surplus of two at every vertex

At each vertex compute

$$
D(p)=\sum_{J\ni p,\ d_J\ge3}P(J,p)
  -8V_p-14b_p+20h_p-28N_p-16X_p .
$$

**Every vertex has $D(p)\ge2$.** The following are lower bounds by $\ell,t$.

| $\ell$ | No $T$ | $t=0$ | $t=1$ | $t=2$ |
|---|---:|---:|---:|---:|
| 0 | 2 | 2 | 47 | 170 |
| 1 | 134 | 2 | 124 | 146 |
| 2 | 68 | 54 | 88 | 230 |

Here is a hand calculation. Write $e=\frac12\sum d_I$ and $m=\binom e2-\sum\binom{d_I}2$ for $e_p,m_p$. Fix $\ell,t$ and the high lines adjacent to $T$ in the point graph. When $T$ exists there are $t$ such lines, or possibly $t-1$ if $\ell t>0$. These give negative parts and the others positive parts. Without $T$ all are negative.

Temporarily allow half-integral $e$ and degree five with table value zero. Raising the degree of a high line from $d$ to $d+1$ gives

$$
\Delta(-8V_p)=32(1+e/2-1/8-d).
$$

There are at least four other lines of degree at least three, so $e\ge(d+12)/2$. For $d=3,4,5$ the increase is at least $52,28,4$ respectively. Each covers any loss in the table. Thus take all high degrees equal to three, raising just one to four if the total is odd. In that case use the smaller value from placing the four in a positive or negative part when both are available. These choices need not be realizable to give a lower bound.

For example, when $\ell=t=0$ take high degrees $3,3,3,3,4$. Then $e=8$, $m=10$ and $V_p=-12+2(4\cdot6+4)-40=4$. The table gives $4\cdot14-12=44$, so $D(p)\ge44-32-14+20-16=2$.

Summing (5) and comparing with (4) gives $\sum_p D(p)\le0$, whereas the vertex bounds give $\sum_p D(p)\ge198$. This excludes a partition into exactly 33 members of $\mathcal L$. The covering theorem now gives $|\mathcal L|\ge34$.

## 8. Independent checks

In addition to the hand calculation, [Python](spread.py) enumerates the domains and images of partial matchings, while [C++20](spread.cpp) enumerates binary matrices and checks the row and column sums. Both count edge weights directly, without the estimates by number of positive parts. They check 81,620 and 796 marked tripartite graphs for degrees three and four respectively, with equality in (5) in 111 and 38 cases. They then check 197 point assignments using nondecreasing high degrees and the positions adjacent to $T$. They only impose elementary restrictions such as even degree sum, the universal adjacency and transversality of degree-six lines, and disjointness of transverse lines. Some assignments may be unrealizable.

```sh
python -B spread.py > py.txt
c++ -std=c++20 -O2 spread.cpp -o spread
./spread > cpp.txt
cmp py.txt cpp.txt
```

The outputs have 249 lines each. The header for each group gives its name, size, minimum gap, multiplicity of that minimum and sum of gaps. The following lines give each gap and its multiplicity. With LF endings the SHA-256 is `3294881fa74031303858923abd4209ed3c89a99a3f4eca2e33ce71604c4b35b9`. The programs check the arithmetic of Sections 6 and 7.
