# At most 98 grids in a putative Conway graph

[中文](squares.zh.md) · [Global bound of 96](linebudget.md) · [Global bound of 97](gap.md) · [Nine grids through a vertex](nine.md) · [Code and counts](squares/) · [Seven-vertex check](squares/audit.py) · [Repeated tips](../double_hits.md)

Suppose an $\operatorname{srg}(99,14,1,2)$ exists. Call a triangle a line and an induced $3\times3$ rook graph a grid. Write $g$ for the total number of grids, $e_p$ for the number through $p$, and $d_T$ for the number containing a line $T$. Call $T$ red if $d_T=6$.

**Theorem.** If no red line passes through $p$ and $e_p=9$, exactly one of the seven lines through $p$ lies in no grid. With or without red lines,

$$
\boxed{g\le98.}
$$

A red line gives [the bound 86](../red_cube.md). Otherwise [the vertex bound of nine](nine.md) gives $9g=\sum_p e_p\le99\cdot9$. We exclude equality. First we prove the local assertion using the matchings between nine squares. We then count crossings along their connecting edges. Only one seven-vertex graph remains. It requires at least 495 repetitions, while composition of three matchings allows at most 396.

## 1. Nine squares at a vertex

The fourteen neighbours of $p$ induce seven independent edges. Together with $p$ they form lines $T_0,\ldots,T_6$. Number the two endpoints other than $p$ on each line by 0 and 1. One endpoint on each of $T_i,T_j$ determines a unique common neighbour other than $p$. For $e=ij$ call the four resulting vertices $X_e$ and index these corners by the two bits specifying the endpoints. The 21 sets partition the 84 non-neighbours of $p$.

The graph $D_p$ on the seven labels joins lines in a common grid. Two intersecting lines determine at most one grid, since their four corners are prescribed. Thus $D_p$ has $e_p$ edges and degrees $d_i=d_{T_i}$. For an edge $e$, $X_e$ is a square with adjacency given by a change of one bit. By [exclusion of degree five](../README.md) and the [four-line theorem](../clique/README.md), if no red line passes through $p$, $D_p$ has maximum degree at most four and contains no four-clique.

For $e_p=9$, [the census](squares/audit.py) visits the $\binom{21}{9}=293930$ edge sets by orbits under permutations of the seven labels. The graphs meeting the conditions split as follows.

| Graph | Labelled | Orbits |
| --- | ---: | ---: |
| No isolated label | 202,545 | 76 |
| Isolate and two nonadjacent degree-four labels with a common non-neighbour | 630 | 1 |
| Other graphs with an isolate | 20,230 | 10 |

Section 3 of [Double hits](../double_hits.md) excludes the middle row. The last ten have exactly one isolate each. We will rule out the first row.

Every vertex outside a grid has exactly one neighbour in it, as recalled in the [four-line proof](../clique/README.md). If $e$ is an edge of $D_p$ and $f\ne e$, a corner $x\in X_f$ has $1-|e\cap f|$ neighbours in $X_e$. In particular two squares with disjoint labels are joined by a perfect matching. Among the 51 vertices comprising $p$, its fourteen neighbours and the nine squares, these matchings are the only unknown edges.

## 2. Adding one square at a time

Write $Y$ for the vertices already present and $B$ for their adjacency matrix. Initially take $p$ and its fourteen neighbours. For distinct $u,v\in Y$ we must have

$$
K_{uv}=(B^2+B)_{uv}\le2. \tag{1}
$$

For an incoming corner $x$ let $S_x=N(x)\cap Y$. In addition to its two specified endpoints it must choose one vertex in each old square with disjoint labels.

* A choice cannot contain both members of an old pair already at $K_{uv}=2$. For every $y\in Y$ it must meet the closed neighbourhood of $y$ in at most two vertices. These are (1) for old pairs and for $(x,y)$ respectively.
* The four new corners must choose different vertices in each required old square. For adjacent new corners $x,x'$ and $y\in S_{x'}$, the bound on the closed neighbourhood intersection for $(x,y)$ drops to one, since $x'$ supplies another common neighbour. The two neighbours of $x$ in its square are opposite and their sets $S$ are disjoint. The square and the endpoints already ensure (1) within the new square.
* Apply both forms of Section 3. From the seventh square on, check that every still absent corner has some choice in isolation. Different corners may use incompatible choices at this stage.

Each of the seven lines admits an independent exchange of endpoints. Read each matching in the order induced by [the input](squares/cases.txt) and the program's ordering of the older squares. Write the images of new corners $0,1,2,3$ in order. If some exchange preserving all earlier matchings strictly decreases the first image, discard the branch. A lexicographically smallest relabelling of any actual configuration among these $2^7$ possibilities survives. No automorphism of the full graph is assumed.

After the ninth square each of the 48 other corners has a domain of possible $S_x$. For each old pair, exactly $2-K_{uv}$ distinct missing corners must see both members. If $a$ corners have the pair in every choice and $b$ have it in some choice, we need

$$
a\le2-K_{uv}\le b.
$$

Equality on the left forbids all other corners from using the pair. Equality on the right forces every able corner to use it. Iterate deletions until contradiction or stability. Each corner counts at most once, regardless of its number of choices.

## 3. Two forms and integer witnesses

The full adjacency matrix satisfies $A^2+A=12I+2J$. Its eigenvalues orthogonal to the constants are among $3,-4$, and the row sum is 14. Thus both

$$
Q_+=A+4I,\qquad Q_-=3I-A+J/9
$$

are positive semidefinite. Test them on vectors supported on the vertices with known adjacency.

For each square $e$ write $x=(x_0,x_1)$ and take three unit vectors

$$
u_{e,a}=\tfrac12\sum_{x\in X_e}\chi_a(x)\mathbf1_x,\qquad
(\chi_0,\chi_1,\chi_2)=((-1)^{x_0},(-1)^{x_1},(-1)^{x_0+x_1}).
$$

The square adjacency matrix has respective eigenvalues $0,0,-2$ on them. The six balanced sign patterns on four vertices are exactly these three characters and their negatives. A matching acts by a signed permutation $a\mapsto(\sigma_a,\rho(a))$, so $\chi_a(x)=\sigma_a\chi_{\rho(a)}(y)$ for matched $x,y$.

Assign coefficients $z_{e,a}$ to the $u_{e,a}$. Put $S=\sum_e(z_{e,0}^2+z_{e,1}^2)$ and $B_2=\sum_e z_{e,2}^2$. Let $s_i$ be the sum of the single-bit coefficients for label $i$. Counting each pair once, put

$$
H=\sum_{\{e,f\}:\,e\cap f=\varnothing}\sum_{a=0}^2
\sigma_a z_{e,a}z_{f,\rho(a)}.
$$

Allow the seven endpoint differences, indicator of endpoint 0 minus indicator of endpoint 1. They are pairwise orthogonal for both forms, with diagonal entries 6 and 8 respectively, and pairings $2s_i$ and $-2s_i$ with the square combination. Minimize over their coefficients by completing squares. Multiplying the results by 3 and 2 respectively gives

$$
\begin{aligned}
F_+&=12S+6B_2+6H-2\sum_i s_i^2\ge0,\\
F_-&=6S+10B_2-4H-\sum_i s_i^2\ge0.
\end{aligned}\tag{2}
$$

The [form test](squares/forms.hpp) uses floating point to suggest witnesses. A diagonal shift of $10^{-4}$ in the inverse update avoids problems with zero pivots. A rejection requires a **strictly negative integer** value in the unshifted (2) after scaling the largest absolute coordinate to $10^6$ and rounding. An unsuccessful proposed rejection throws an error. With at most 27 coefficients and 36 pairs of squares, intermediate absolute values are below $10^{16}$ in signed 64-bit arithmetic. A missed negative direction can only keep extra branches.

`--audit` also [checks the original forms](squares/original.hpp) from adjacency lists. Give the endpoint differences coefficients $-s_i/3$ for $Q_+$ and $s_i/4$ for $Q_-$. Scale the entire vector by 30 and 8 respectively to clear denominators. The resulting values of $Q_+$ and $9Q_-$ must equal $300F_+$ and $288F_-$ respectively. This mode also recalculates (1) directly after every insertion and compares the incremental counts.

| At the ninth square | Count |
| --- | ---: |
| Joined, before endpoint exchanges | 99,798,653 |
| After exchanges and the forms | 458,460 |
| A choice for each missing corner separately | 55,519 |
| After iterating the common-neighbour test | 1 |
| After trying every choice of one corner | **0** |

[The last graph](squares/last.txt) has label pairs `45 36 01 23 12 04 34 14 13`. The 48 domains have a total of 376 choices. For corner $(0,0)$ of $X_{35}$ just two remain. Fix either one, starting from the same state each time, and repeat the pair test of Section 2. Both give contradictions. The [standalone replay](squares/last.py) uses sets and integer counts, without invoking the form test. This excludes all 76 cases and proves the local assertion.

## 4. Counting along connecting edges

Suppose $g=99$. Every vertex lies in nine grids and, by Sections 1–3, on a unique line $O$ of degree zero. Degrees below refer to the number of grids on a line.

Two disjoint edges of $D_p$ give two grids intersecting just in $p$, a crossing. The number at $p$ is

$$
m_p=\binom92-\sum_{i=0}^6\binom{d_i}{2}.
$$

Use the [crossing selection](../double_hits.md). There are three partitions of four vertices into two pairs, two of which are pairs of opposite sides of a square. Thus the matching between the squares preserves at least one such partition. Choose just one. Complete each side and its image to lines. This gives two pairs of disjoint lines with exactly two connecting edges per pair. Call the unused vertex on each line its tip. Let $c(T,U)$ count selections of this line pair.

A centre must be a common neighbour of the two tips. The centre and the pair determine both grids, so $c\le2$. If selected twice, the two centres are nonadjacent, since otherwise the edge between them lies in two triangles. In the same grid on either side the candidate centres would be the other two vertices on the transverse line through the tip, hence adjacent. Both grids must therefore change.

**Fix a directed edge $py$** with line $I=T_i$. The three vertices of $I$ have disjoint sets of twelve neighbours off $I$, called fibres. Each induces six mate pairs and any two fibres are joined by a perfect matching, as in [the bridge count](../bridges.md). Label each pair at $p$ by its line through $p$. Remove the $d_i$ pairs used by grids on $I$. Their images in the other fibres are also mate pairs.

Pull the remaining mate pairs at $y$ back to the fibre at $p$ by the matching. This pairs up the multiset

$$
\{j,j:\ j\ne i,\ ij\notin E(D_p)\}.
$$

An equal-label pair is intact and has weight zero. For unequal labels $j,k$, let $U$ be the line at $y$. Each of $T_j,U$ and $T_k,U$ has exactly two connecting edges. Set

$$
r(j,k)=\min(2,d_j-[jk\in E(D_p)]),\qquad
h=c(T_j,U)+c(T_k,U).
$$

**We claim $c(T_j,U)\le r(j,k)$.** Write $U=\{y,a,b\}$ with $a\in X_{ij}$ and $b\in X_{ik}$. The bridges to $T_j$ are $py$ and the edge from an endpoint of $T_j$ to $a$, leaving tip $b$. In a selection of this pair the grid containing $T_j$ has another line $T_l$ through $p$, with centre $s\in X_{jl}$. If $l=i$, vertex $y$ belongs to both grids. If $l=k$, the outside vertex $b$ sees both $s$ and an endpoint on $T_k$ in that grid. Both are impossible. Two selections require different $l$, proving the claim.

Write $o_T=[d_T=0]$ and $o_j=o_{T_j}$. For unequal labels,

$$
h+2o_U-o_j-o_k\le w(j,k)
:=\max\{2,r(j,k)+r(k,j)\}-o_j-o_k. \tag{3}
$$

Indeed $h=0$ if $o_U=1$. A mixed pair with one degree-zero label has weight one.

The correction cancels on summing over all directed edges. A split degree-zero mate pair contributes $+2$ on the right side of the matching. On reversing direction its two endpoints contribute $-1$ each. Every selected line pair has two connecting edges with two directions each, and each crossing selects two pairs. Thus the sum of all $h$ is $8\sum_p m_p$.

Let $W_i$ be the maximum weight of a pairing of the above multiset. Each base line $T_i$ gives two directed edges out of $p$, whence

$$
\sum_p4m_p\le\sum_p\sum_i W_i. \tag{4}
$$

Read each two digits as one edge. Degrees and maxima are in label order $0,\ldots,6$. One can pair the least remaining label with each possible partner recursively. Even the largest multiset, on six labels, has only 388 pairings with the copies of each label indistinguishable.

| Edges | Degrees | $m_p$ | $W_0,\ldots,W_6$ | $4m_p-\sum_iW_i$ |
| --- | --- | ---: | --- | ---: |
| `010203041213142535` | 4433220 | 16 | 2, 2, 8, 8, 10, 10, 24 | 0 |
| `010203041213152425` | 4442220 | 15 | 2, 2, 2, 10, 10, 10, 24 | 0 |
| `010203041213152434` | 4433310 | 15 | 2, 2, 6, 6, 4, 16, 22 | 2 |
| `010203041213152435` | 4433220 | 16 | 2, 2, 6, 6, 10, 10, 24 | 4 |
| `010203041213152445` | 4432320 | 16 | 2, 2, 8, 11, 6, 11, 24 | 0 |
| `010203041213243545` | 4333320 | 17 | 2, 6, 6, 8, 8, 12, 24 | 2 |
| `010203041213253545` | 4333230 | 17 | 2, 6, 8, 8, 12, 8, 24 | 0 |
| `010203041215253435` | 4333230 | 17 | 2, 6, 6, 8, 12, 6, 24 | 4 |
| `010203121425343545` | 3333330 | 18 | 8, 8, 8, 8, 8, 8, 24 | 0 |
| `010203141524253435` | 3333330 | 18 | 8, 8, 8, 8, 8, 8, 24 | 0 |

All gaps are nonnegative. Thus (4) is tight, only rows with zero gap occur, each pairing attains its maximum, and every instance of (3) is tight.

## 5. The three matchings cannot all preserve the degree-zero pair

[Checking all maximizers](squares/audit.py) on the six tight rows gives two facts.

1. Among the remaining pairs only the degree-zero pair can stay intact.
2. On a degree-three base the degree-zero pair must stay intact.

On a positive-degree base, an intact degree-zero pair must map to a degree-zero pair, by the first fact in reverse. There is exactly one such pair in each fibre. The three matchings cannot all preserve them. Going around the fibres would give a permutation of two vertices. The identity gives two transverse triangles and a grid with the base, contrary to degree zero. A swap gives a six-cycle whose opposite vertices are joined by the three mate edges. This is $K_{3,3}$, giving three common neighbours to two vertices on the same side.

Hence there is no degree-three line. Only the second row remains. Call the degree-four labels $H_1,H_2,H_3$ and the degree-two labels $L_1,L_2,L_3$. The $H$ labels form a triangle and $L_i$ is adjacent just to the other two $H_j$. There is also the isolate $O$. There are $99\cdot3/3=99$ lines of each of degrees two and four.

## 6. At least 495 repetitions and at most 396

Let $M$ count degree-two sides of line pairs with $c(T,U)=2$, counting both sides when both have degree two. On a directed connecting edge count only sides at the initial vertex. Each occurrence gives two connecting edges directed out of its side, so this counts $2M$.

* On base $O$ the maximum 24 requires six pairs of weight four. Equality in (3) makes both line pairs for each such weight selected twice. Three degree-two labels have two copies each, giving 12 over the two directions.
* On base $H_i$ only $L_i,O$ remain, with two copies each, paired into two mixed pairs. At most one terminal line has degree zero. For at least one positive-degree terminal line, equality in (3) gives two selections on the $L_i$ side. The three bases and two directions contribute at least 6.
* On base $L_i$ the other labels are $H_i,L_j,L_k,O$, with $\{i,j,k\}=\{1,2,3\}$. Abbreviate them to $H,J,K,O$. There are just two ways to attain weight ten. Each row below concerns one directed edge.

| Pairing | Weights | Initial degree-two sides selected twice |
| --- | --- | ---: |
| $OO,HJ,HK,JK$ | $0+3+3+4$ | 2 |
| $HO,HO,JK,JK$ | $1+1+4+4$ | 4 |

In $HJ,HK$ the low side is capped at one. In $JK$ both sides attain two. Each vertex has six outgoing edges on degree-two bases, contributing at least 12. By Section 5 each such base has at least one matching splitting the degree-zero pair. Both directions then use the second row, adding at least 4 per line. Consequently

$$
2M\ge99(12+6+12)+4\cdot99=34\cdot99.
$$

Fix a degree-two line $T$ and tip $q\in T$. The two centres lie one each on the two other lines through $q$ sharing a grid with $T$, with two choices on each. Their other common neighbour is the opposite tip $r$. Thus there are at most four positions for $r$. At most two lines $U,V$ can use one $r$, since either non-tip vertex on $T$ has only two common neighbours with $r$. Count one repetition $(T,q,r)$ if both lines occur. Their total $B$ satisfies

$$
B\ge M-4\cdot3\cdot99\ge5\cdot99=495. \tag{5}
$$

**Viewed from $r$**, the [repetition argument](../double_hits.md) gives two nonadjacent labels $U,V$ in $D_r$ with at least two common neighbours. Indeed, the two centres give those common neighbours. The two non-tip vertices on $T$ each see one non-$r$ endpoint on each of $U,V$ and occupy opposite corners of $X_{UV}(r)$. These corners are adjacent, excluding a grid on $U,V$. Each such diagonal edge uniquely determines $T$ and its third point $q$.

The only possible nonedges of this type are $H_i,L_i$. Fix a degree-four line $H$ and, at each $r\in H$, let $L(r)$ be the unique degree-two line there sharing no grid with $H$. Let $b_r\le2$ be the number of diagonal edges in $X_{H,L(r)}(r)$. We claim

$$
\sum_{r\in H}b_r\le4. \tag{6}
$$

After removing the mate pairs used by the four grids on $H$, each fibre has just four vertices, the pairs for $L(r)$ and the degree-zero line. Every matching splits both pairs. Traverse the three fibres in a fixed cyclic order to get a permutation $\pi_r$ of each four-set. For the matching $f$ from one fibre to the next, $\pi_{r'}=f\pi_r f^{-1}$.

Start at an endpoint of $L(r)$ and take two steps. Reaching the backward one-step image of the other endpoint gives precisely a diagonal edge. Thus $b_r=2$ means $\pi_r$ interchanges the endpoints of $L(r)$. If also $b_{r'}=2$, choose the cyclic order so $r'$ follows $r$. Then $f$ maps the first pair to a two-cycle of $\pi_{r'}$. But on four vertices, if one mate pair is a two-cycle, every two-cycle is a mate pair. This contradicts splitting. At most one of the three counts can be two, proving (6).

Each repetition belongs to one diagonal edge for one degree-four line. Hence $B\le4\cdot99=396$, contradicting (5). This excludes $g=99$. $\square$

## 7. Reproduction

Work in [`density/squares`](squares/) with Python 3.10 or later and C++20, using only standard libraries. See the separate checks of the [vertex bound](nine.md), [four-line theorem](../clique/README.md) and [red-line bound](../red_cube.md). The quick checks cover the seven-vertex census, all optimal pairings, the saved transcript and the final graph. They do not rerun the entire search.

```bash
python3 -B audit.py
python3 -B last.py
```

For a full run in Bash, stopping on any error, use

```bash
set -e
g++ -std=c++20 -O3 -march=native -Wall -Wextra -pedantic search.cpp -o search
./search --audit < cases.txt > run.txt 2> test.txt
python3 -B audit.py run.txt
diff -u last.txt test.txt
python3 -B last.py test.txt
```

Each [input line](squares/cases.txt) lists nine pairs in insertion order. Each [output line](squares/counts.txt) repeats that list followed by the five counts of Section 3. A `TEST` record lists the matchings from square $i$ to square $j$, ordered by increasing $i$, then increasing $j<i$, skipping pairs sharing a label. Each four-digit word gives the images of $0,1,2,3$ with corner number $x_0+2x_1$. `OPEN` indicates a surviving candidate and exit status 1. Input or internal errors give status 2. One may split the input by lines and concatenate standard outputs for the checker.

**Optional second route.** With `--project` the search strengthens the form test for individual missing corners before the pair test. This changes the intermediate counts. For any candidate $S_x$, add $2w\mathbf1_x$ to the vector. Write $\epsilon_i$ as $1$ or $-1$ for a selected endpoint 0 or 1 on line $i$, and zero otherwise. Substitute

$$
s_i\longmapsto s_i+w\epsilon_i,\qquad
H\longmapsto H+w\sum_e\sum_{y\in S_x\cap X_e}\sum_a\chi_a(y)z_{e,a}.
$$

Also add $44w^2$ and $22w^2$ to $F_+$ and $F_-$ respectively. To see this, the seven endpoint sums and $\mathbf1_p$ are orthogonal to the endpoint differences and all square contrasts for both forms. Put $b_i=|\epsilon_i|$, with exactly two ones.

* In $Q_+$ eliminate $\mathbf1_p$ first. The endpoint sum matrix changes from $10I$ to $10I-J$, with pairings $b$ against $\mathbf1_x$. Since $b^\top(10I-J)^{-1}b=1/3$, the coefficient is $3\cdot4(4-1/3)=44$.
* In $Q_-$ eliminate just the endpoint sums. Their matrix is $4I+4J/9$ with pairings $v=2\mathbf1/9-b$. Now $v^\top(4I+4J/9)^{-1}v=13/36$, giving $2\cdot4(28/9-13/36)=22$.
