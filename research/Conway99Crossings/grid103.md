# At most 103 grids in a Conway 99-graph

[中文](grid103.zh.md) · [29 certificates](grid103.txt) · [Python](grid103.py) · [C++20](grid103.cpp) · [Red lines](red_rows.md) · [Earlier bound of 104](slots.md) · [Index](README.md)

**Theorem.** If a strongly regular graph with parameters $(99,14,1,2)$ exists, its number $g$ of induced $3\times3$ rook graphs satisfies

$$
\boxed{g\le103.}
$$

Call such a rook graph a grid and a triangle a line. A red line lies in six grids. The [row and matching argument](red_rows.md) gives $g\le102$ in the presence of a red line. In the remaining case we prove

$$
511\cdot9g\le4831\cdot99.
$$

At $g=104$ the left side exceeds the right by 27. The finite check uses only integer arithmetic on seven-vertex graphs. It requires no symmetry, four-line theorem, bound on the number of grids at a point or external exclusion of red lines.

The [short proof of 104](slots.md) counts repetitions at ordered pairs of tips. Here we retain **all** line pairs selected twice at those tips, as the edges of a small bipartite graph. A vertex of degree two rules out certain diagonals. Transposing the graph gives a correction whose sum vanishes globally.

## 1. Four hits per crossing

We use [the basic counts in Sections 1 and 3](README.md) and the [lemma on vertices of degree four](double_hits.md). Adjacent vertices have one common neighbour, distinct nonadjacent vertices have two. Every vertex outside a grid has exactly one neighbour in it. Two intersecting lines determine at most one grid.

The point graph $D_p$ has as vertices the seven lines through $p$, with adjacency for lines in a common grid. The degree $d_T$ of a line $T$ is the number of grids containing it. We now assume there are no red lines, so $0\le d_T\le4$ since degree five is impossible. Write $e_p=|E(D_p)|$. Then $\sum_p e_p=9g$. For every pair $v=\{I,J\}$ write $C_v=N(I)\cap N(J)$. For an edge, $|C_v|\le3$ follows from the degree bound. For a nonedge, four common neighbours would leave two vertices of degree four with a common non-neighbour, contrary to the cited lemma. Thus

$$
|C_v|\le3. \tag{1}
$$

Two disjoint edges in $D_s$ give two grids intersecting only at $s$, a crossing with centre $s$. A grid corresponding to $f=\{A,I\}\in E(D_s)$ participates in

$$
k_f=e_s+1-d_A-d_I
$$

crossings there. The four non-neighbours of $s$ in each grid form a square. The edges between the two squares form a perfect matching. At each crossing fix one pair of opposite edges matched to opposite edges. Such a choice exists since at most two edges map to diagonals.

Complete a selected edge and its image to lines $T,U$. They are disjoint and joined by just two edges, which form a matching. The unused points $p\in T,q\in U$ are their tips and are nonadjacent. Each crossing selects two line pairs, hitting two lines in each grid. When the two hit lines in a grid are rows, both tips lie on the column through the centre. Call that column the **carrier** of the hits. Interchange rows and columns when the hit lines are columns.

With $T$ and the tip $p\in T$ fixed, there are at most

$$
u_T=12-2d_T
$$

distinct partner lines. Each pair is selected at most twice. If selected twice, its centres are the two common neighbours $s,t$ of $p,q$, and the grid changes on each side. In particular at most $u_T$ hits occur on $T$ at tip $p$ in any specified grid. A line of degree one occurs only in pairs selected once. See [Section 1 of the repetition count](double_hits.md).

We also use the following observation. **Every grid containing $T$ is disjoint from its partner $U$.** The tip $q$ has no neighbour on $T$, so it cannot be in the grid. If one of the other points of $U$ is in the grid then the remaining point sees both it and a point of $T$, hence is also in the grid. This leaves $q$ with two neighbours inside, a contradiction.

## 2. The bipartite graph of two tips

Fix an ordered pair $(p,q)$ of distinct nonadjacent points, with common neighbours $s,t$. Write $ps$ for the line containing the edge $ps$. Let

$$
v=\{ps,pt\}\text{ in }D_p,\qquad v'=\{qs,qt\}\text{ in }D_q.
$$

For fixed $p,v$, choose $s,t$ off $p$, one on each line of $v$. Their common neighbour other than $p$ is $q$. The four choices give a $2\times2$ array $X_v(p)$ indexed by $s,t$. The 21 arrays partition the 84 non-neighbours of $p$.

Form $H_{pq}$ with parts $C_v,C_{v'}$. Join $T,U$ if this pair is selected twice with tips $p,q$. Its two centres must be $s,t$, so the lines do belong to those parts. Reversing the ordered pair transposes the graph.

**Lemma 1.** All degrees in $H_{pq}$ are at most two. If $T$ has degree two in $H_{pq}$ then $d_T=2$.

**Proof.** Fix $a\in T\setminus\{p\}$. Each partner supplies a different common neighbour of $a,q$, so there are at most two. Suppose there are two partners $U,V$ and a third grid $G$ on $T$. Then $q$ is outside $G$. Its neighbour $y$ in $G$ is off $T$ and not adjacent to $p$, since otherwise it is $s$ or $t$ and $G$ is one of the two grids already used. Thus $y$ sees some point $a$ of $T$ other than $p$. Both common neighbours of this $a$ and $q$ already lie on $U,V$, contradicting disjointness of $G$ from both partners. The argument is symmetric. $\square$

**Arrows.** Each vertex $U$ of degree two on the $q$ side has neighbours $T,T'$. Draw an arrow in $D_p$ with

$$
f=\{T,T'\}\longrightarrow v.
$$

As in the [diagonal argument](grid104.md), the two points of $U$ off $q$ occupy a diagonal of $X_f(p)$. Each sees one point off $p$ on each of $T,T'$, and they see different points on each line. They are adjacent, so $f$ cannot be an edge, as then they would be opposite corners of a grid. Also $v\subseteq C_f$. The endpoints of a used diagonal determine $U$ and its third point $q$, hence the arrow. Count the two diagonals separately even if both point to the same target.

**Lemma 2.** If $q\in X_v(p)$ is an endpoint of a diagonal used by $v\to w$, both members of $w$ have degree zero in $H_{pq}$.

**Proof.** The line $L$ completing that diagonal contains $q$. For either $T\in w$ one corresponding crossing has centre $r\in T\setminus\{p\}$. The grid $K$ on the $L$ side contains $q,r$, with $p$ on the other side. If $T$ had a neighbour $U$ in $H_{pq}$, then $r$ would see a point $y\in U$ off $q$. Since $y$ sees $q,r$ in $K$, it must be in $K$. The edge $qy$ puts $U$ in $K$, yet $K$ contains $r\in T$, contrary to the observation at the end of Section 1. $\square$

## 3. A lower bound from the grids

Set $\gamma_f=-1$ for an edge $f$ of $D_s$ incident with a vertex of degree one, and $\gamma_f=1$ otherwise. In the corresponding grid, a hit on $T$ with carrier $I$ has weight zero if $d_T=1$. Otherwise its weight is $\mu(T,I)+\gamma_f$, where

$$
\mu(T,I)=
\begin{cases}
25 & d_I\ge2,\\
27 & d_I=1,\ d_T=2,\\
31 & d_I=1,\ d_T\ge3.
\end{cases}
$$

Let $Z$ be the sum of all hit weights. For $f=\{A,I\}\in E(D_s)$ let $\ell_f$ count its endpoints of degree one. With brackets for indicators, set

$$
W(f)=(52+8[\ell_f>0])k_f-300\ell_f-32[\{d_A,d_I\}=\{1,2\}].
$$

We claim

$$
Z\ge\sum_s\sum_{f\in E(D_s)}W(f). \tag{2}
$$

Initially count each of the two hits on this side at 26, or at 30 if $\ell_f>0$. We show that the two deductions in $W$ cover the overcount.

Fix a grid and a column $I$. Consider only hits with this carrier. Let $\alpha_i$ be the three row degrees and $x_i$ count crossings centred on row $i$ hitting the other two rows. The number of hits on row $i$ with tip at its intersection with $I$ is

$$
h_i=\sum_{j\ne i}x_j\le12-2\alpha_i.
$$

Let $z$ count the rows of degree one.

* If $d_I=1$, the overcount per hit is 30 on a row of degree one, 4 on a row of degree two and zero otherwise. Thus each row of degree one costs at most 300 and each row of degree two at most 32.
* If $d_I\ge2$ and $z=0$ there is no overcount. For $z=1$ let the first row have degree one. The overcount is $26h_1+12x_1$. Since $h_2,h_3\le8$, we have $2x_1+h_1\le16$, giving at most $20h_1+96\le296$.
* If $d_I\ge2$ and $z=2$ let the first two rows have degree one. The overcount is $36(x_1+x_2)+52x_3=26(h_1+h_2)+10h_3\le600$.
* If $d_I\ge2$ and $z=3$ the overcount is $30\sum_i h_i\le900$.

Thus on this column deduct 300 at each row of degree one. When the column has degree one, also deduct 32 at each row of degree two. Sum over columns, then interchange rows and columns. At each cell we have deducted 300 once for each degree-one endpoint and 32 once for degrees $\{1,2\}$. This proves (2).

## 4. An upper bound from the tips

At each point $p$ separately choose a number $M_T$ for every line through it. Require

* $M_T=0$ for $d_T\le1$ and $M_T=26$ for $d_T=2$.
* $M_T\ge26$ for $d_T\ge3$, raised to $M_T\ge30$ if $T$ has a neighbour of degree one in $D_p$.

For a pair selected once, the weight on the $T$ side is at most $M_T$. Indeed the carrier is adjacent to $T$ in $D_p$ and a degree-one carrier forces $\gamma_f=-1$ at the centre.

For a pair selected twice, leave the $\gamma$ terms at the crossing centres. At a crossing with edges $f,f'$ of $D_s$, let $j$ of the two selected pairs be pairs selected twice. They leave $j(\gamma_f+\gamma_{f'})$ there. If either edge has an endpoint of degree one this is nonpositive. Otherwise it is at most 4. Let $m_s^*$ count disjoint edge pairs in $D_s$ with all four endpoint degrees at least two. The terms left at the centres total at most $4\sum_s m_s^*$.

At tip $p$ a pair selected twice has carriers $v=\{I,J\}=\{ps,pt\}$. Count every distinct partner at $M_T$, for a total at most $u_TM_T$. For each partner selected twice add

$$
\Delta_{T,v}=\mu(T,I)+\mu(T,J)-M_T.
$$

Write $x_T$ for the degree of $T$ on the $p$ side of $H_{pq}$. These additions amount to $\sum_{T\in C_v}\Delta_{T,v}x_T$. The individual $\Delta$ may be negative.

### Two corrections with zero sum

Let $D=|E(H_{pq})|$ and let $a,b$ count the degree-two vertices on the $q$ side and the $p$ side respectively. For every ordered pair $(p,q)$ add

$$
\operatorname{sgn}(a-b)\psi_D,\qquad
\psi_2=22,\quad\psi_3=20,\quad\psi_4=12,
$$

with all other $\psi_D=0$. Reversing the tips keeps $D$ fixed and interchanges $a,b$. Thus this correction sums to zero over the whole graph. Take $\operatorname{sgn}(0)=0$.

Give every possible arrow $f\to v$ in $D_p$ a nonnegative price $\pi_{fv}$. For each actual arrow add $\pi_{fv}$ once on the entire source diagonal and subtract $\pi_{fv}$ at the tip $q$ in the target array. This correction sums to zero separately at each $p$.

### Bounding one diagonal

Take any pair $v$ in $D_p$ and one diagonal of $X_v(p)$. Choose $w=\varnothing$ for no outgoing arrow, setting $\pi_{v\varnothing}=0$. If $v$ is a nonedge we can also choose $w\in\binom{C_v}{2}$. At one endpoint $q$ of this diagonal, let $r_f$ count incoming arrows $f\to v$ at this tip, for each nonedge $f$ within $C_v$. Sections 1 and 2 give the following constraints on the actual nonnegative integers.

$$
\begin{gathered}
x_T\le1+[d_T=2],\qquad x_T=0\quad(T\in w),\\
\sum_{f\ni T}r_f\le x_T,\qquad
D=\sum_{T\in C_v}x_T,\quad a=\sum_f r_f,\quad b=\#\{T:x_T=2\},\\
\max_T x_T\le D-a\le3.
\end{gathered} \tag{3}
$$

Use zero for an empty maximum. In the last line $D-a$ counts the positive-degree vertices on the $q$ side and the graph is simple. Both endpoints of the diagonal share the same $w$. Bounding their contributions separately for this choice gives the following upper bound for the diagonal, with the maximum subject to (3).

$$
Q_v=\max_{w,x,r}\left\{\pi_{vw}
  +2\left(\sum_{T\in C_v}\Delta_{T,v}x_T
       +\operatorname{sgn}(a-b)\psi_D-\sum_f\pi_{fv}r_f\right)\right\}. \tag{4}
$$

Each array has two diagonals. Combining the counts gives

$$
Z\le\sum_p\left(4m_p^*+\sum_{T\ni p}u_T M_T+2\sum_v Q_v\right). \tag{5}
$$

This is a global bound. The correction for reversing tips need not vanish at an individual point.

## 5. The seven-vertex check and the sum

**Local inequality.** Every seven-vertex graph of maximum degree at most four satisfying (1) admits choices of $M,\pi$ as above such that

$$
\boxed{511e_p+4m_p^*+\sum_{T\ni p}u_TM_T
       +2\sum_v Q_v-\sum_{f\in E(D_p)}W(f)\le4831.} \tag{6}
$$

Here $v$ runs over all 21 pairs. As a tight example take the edge set `04 13 14 25 26 35 36 45 46 56` with degrees $1,2,2,3,4,4,4$. Set

$$
2M=(0,52,52,81,112,100,100).
$$

In order $15\to34,16\to34,23\to56,24\to56,34\to15,34\to16,34\to56$, take $2\pi=(38,38,24,12,32,32,12)$. Only six $Q_v$ are nonzero.

| $v$ | 15 | 16 | 23 | 24 | 34 | 56 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $Q_v$ | 19 | 19 | 12 | 6 | 58 | 91 |

The left side of (6) is $5110+64+1283+410-2036=4831$.

**Certificates.** Of the 478 isomorphism classes, 449 use a common rule. For $d_T\ge3$, use $M_T=50+6\min(2,l_T)$ where $l_T$ counts the degree-one neighbours of $T$. Set all $\pi$ to the same constant, trying $0,12,16,20,22$ in order until (6) holds. The other 29 classes use the [412 integers in the table](grid103.txt). The first word of each row concatenates the edges in lexicographic order with labels 0 through 6. Then come the seven $2M_T$ and the allowed $2\pi_{fv}$ in lexicographic order of $(f,v)$. Transport by an isomorphism preserves (6). Numerical optimization was used in the search. Verification takes the integers as input and recomputes the maxima.

[Python](grid103.py) generates realizations of nondecreasing degree sequences. The 11,133 retained graphs in fixed degree order each contribute $7!/\prod_i n_i!$ to the labelled census, with $n_i$ the number of vertices of degree $i$. It enumerates $x,r$ in (3) directly. If any $r_f>0$ then $|C_v|\le3$ forces $w=\varnothing$. If all are zero it uses the largest allowed $\pi_{vw}$ avoiding vertices of positive degree.

[C++20](grid103.cpp) traverses all $2^{21}$ edge sets and marks orbits by permutations of the seven vertices. On one representative of each class it directly enumerates three columns of the bipartite graph, including empty and repeated columns. Each column is empty, a singleton or a nonedge within $C_v$. This is equivalent to (3). Given $x,r$, create $r_f$ columns with neighbourhood $f$, then one singleton column per remaining unit of degree. There are $D-a\le3$ columns. Pad with empty columns.

Both programs use only standard libraries. Run in this directory.

```sh
python3 -B grid103.py
g++ -std=c++20 -O3 grid103.cpp -o grid103
./grid103
python3 -B grid103.py --hist > python.txt
./grid103 --hist > cpp.txt
cmp python.txt cpp.txt
```

The columns are $e_p$, the chosen constant ($-1$ for the table), twice the slack in (6), and the number of labelled graphs. All 321 rows agree byte for byte, covering 1,021,888 labelled graphs. With these choices 20,790 graphs attain equality, 18,270 with nine edges and 2,520 with ten. The programs check (6) and the final arithmetic. The passage from crossings to the bipartite graphs, (2) and the cancellations are mathematical arguments.

Finally sum (6). By (2) and (5) the terms other than $511\sum_p e_p$ have nonnegative sum. Hence

$$
511\cdot9g\le99\cdot4831,\qquad 511\cdot9\cdot104-99\cdot4831=27>0.
$$

This excludes $g\ge104$. Together with the red-line case it proves the theorem. $\square$
