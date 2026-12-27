# Zero excess forces at most 93 grids

Use the notation of [the crossing argument](README.md). We show

$$
D=0\quad\Longrightarrow\quad g\le93.
$$

Together with the first certificate this gives $n\ge1236$. Indeed, $n\le1233$ would require $n=1233$, $g=94$ and $D=0$. The next multiple of three is 1,236.

Run `python -B zero.py` with Python 3.10 or later in this directory. The [verifier](zero.py) and its [cell](zero_cells.txt) and [tip](zero_tips.txt) tables use integer arithmetic. See also the [Chinese version](zero.zh.md).

## Counts on a single line

Assume $D=0$. Every nonedge in every $D_p$ has deficit pair $(2,0),(0,2)$ or $(1,1)$. Call the last kind **mixed**.

Fix a line $T$. After deleting the $d_T$ grid pairs from each fiber, $r=6-d_T$ mate pairs remain there. The matchings between fibers preserve the remaining sets, and preserve activity. Count the remaining pairs with two, one and zero inactive members by $b,m,z$, respectively, initially allowing the counts to depend on the fiber.

1. A pair with two inactive members is sent to a mate pair by both matchings out of its fiber, by the reverse-deficit rule of §1 of the crossing argument. These are bijections between such pairs in the three fibers. Hence $b$ is constant. Also $b\ne1$, since the three unique pairs would give a further grid or a $K_{3,3}$.
2. It follows that $m=a_T-2b$ and $z=r-b-m$ are constant. A pair with one inactive member is sent to a mate pair by exactly one of its two matchings. Its image also has one inactive member. This pairs up the $3m$ occurrences without fixed points, so $m$ is even.
3. If $m>0$ then $z>0$. Otherwise every remaining active vertex has an inactive mate. Choose one triangle of active vertices across the fibers. Each of its three vertices belongs to a mixed pair, and the pairing in step 2 must pair these three occurrences among themselves. This is impossible.
4. If $m=0$ and $z=1$, the two remaining active vertices in each fiber belong to two active triangles. The mate edges between the triangles give a further grid. Thus this case too is impossible.

Consequently $w_T=a_T/2$ is an integer in $[0,r]$ with $w_T\ne r-1$. Indeed, $a_T=2r-2$ would give $m+2z=2$, excluded in steps 3 and 4.

## The seven scores at a point

Fix $p$. The mixed nonedges in $D_p$ form a graph on the same seven vertices. Its degree at $T$ is precisely $m$ from the preceding argument. In particular,

* $w_T=1$ forces mixed degree two, since $b\ne1$.
* Any positive mixed degree is at least two and requires $0<w_T<r$.
* For $w_T=2$, positive mixed degree must be four since $2b+m=4$ and $b\ne1$. Then $z>0$ gives $r\ge5$.

Start with all vertices satisfying $0<w_T<r$, dropping vertices with $w_T=2$ and $r<5$. Repeatedly delete vertices with fewer than two nonneighbors in the remaining set, raising this threshold to four for $w_T=2$. This never deletes a vertex of positive mixed degree. Every vertex of score one must survive.

The other score tests are

$$
\sum_{T\ni p}w_T=21-e_p,\qquad
\sum_{T\in S}w_T\ge\#\{\text{nonedges inside }S\}
$$

for every subset $S$ of the seven vertices, and $w_T+w_U\ge2$ on every nonedge. The first two follow by summing deficits and the last by the local obstruction in §2 of the crossing argument.

The verifier takes one representative of each point graph under permutations within degree classes, starting from the degree-ordered enumeration in `verify.py`. For each representative it tries every assignment of scores passing these necessary tests. Subsets are tested as soon as their last vertex receives its score. No sufficiency of the tests is needed.

## A second integer certificate

Split the positive-degree lines into six labels $s(T)$ as follows. A degree-two line can have only scores $0,1,2,4$ by the first section.

| Label | Degree | Further condition | Lower bound $\ell_s$ on $a_T$ | Upper bound $u'_s$ on $a_T$ |
| --- | ---: | --- | ---: | ---: |
| 1 | 1 | | 0 | 10 |
| 2 | 2 | $w_T\ne4$ | 0 | 4 |
| 3 | 3 | | 0 | 6 |
| 4 | 4 | | 0 | 4 |
| 5 | 2 | $w_T=4$ | 8 | 8 |
| 6 | 6 | | 0 | 0 |

A degree-zero line has label zero and coefficient zero. The other coefficients are in [zero.py](zero.py). Write $B=41148$, $U_3=17768$, $U_4=18375$, with the other $U_s$ zero. Use the signed matrix $F$ in that file. The crossing bonus $t$ is unchanged.

Index the cell weights $W$ and nonnegative tip weights $\lambda$ as in §4 of the crossing argument, using the labels in place of degrees in the table keys and templates. Always compute the crossing count $k=e_p+1-d_T-d_U$ using **degrees**. For a line of a grid set

$$
h_{G,L}=\sum_{q\in L}\left(\lambda_{G,L,q}-F(s(L),s(L^\perp(q)))\right).
$$

The grid test is

$$
\sum_{p\in G}W(G,p)
+\sum_{L\subset G}\max(\ell_{s(L)}h_{G,L},u'_{s(L)}h_{G,L})
\le\sum_{\text{hits in }G}\left(U_{s(L)}+[d_L=1]Bt+\lambda_{G,L,q}\right).
$$

The cell types used for minimization come from all surviving point assignments. The maximum on the left is at least $a_L h_{G,L}$. Thus, exactly as in the derivation of (6), the tip bound, total line bound and (4) imply

$$
\sum_p\left(4B m_p+\sum_{G\ni p} W(G,p)\right)
\le\sum_p\sum_{T\ni p}\theta_p(T)a_T,
$$

where

$$
\theta_p(T)=2B[d_T>0]+\min(2,d_T)U_{s(T)}
+\sum_{V\sim_{D_p} T}F(s(T),s(V)).
$$

Finally the point test is

$$
4B m_p+\sum_{G\ni p}W(G,p)-2\sum_{T\ni p}\theta_p(T)w_T
>1\,000\,000 e_p-8\,540\,000.
$$

There are 588 graph representatives and 76,210 surviving score assignments, giving 253 cell types. The point test has minimum margin **4,250**. The grid test has minimum margin **63** over 1,596 templates. Summation gives

$$
0>9\,000\,000 g-99\cdot8\,540\,000.
$$

At $g=94$ the right side is $540\,000$ and it increases with $g$. Hence $g\le93$ at zero excess. This is a computer-assisted proof, with the reductions above outside the program.
