# A bound from the three parallel lines of a grid

For a putative $\operatorname{srg}(99,14,1,2)$, let $n$ count unordered pairs of disjoint triangles with exactly two joining edges and $g$ the number of induced $3\times3$ rook grids. We obtain

$$
\boxed{n>1061+2g,\qquad 5(n-1248)>6(g-93),\qquad n\ge1251.}
$$

Write $D=2(n-2079+9g)$ for the excess. The first inequality leaves only $g=93$, $D=12$ at $n=1248$. The second excludes that case and also gives the stated lower bound on its own. The proof uses the [geometry of crossings](README.md), the [charges on lines](excess.md) and the [two improvements to the point test](incidence.md#2-two-local-improvements). The new ingredient is the [ternary colouring lemma](colour.md). Earlier coefficient files are not needed. [中文说明](ruling.zh.md)

## 1. The grid correction

There are two rulings in a grid, the rows and the columns. Labels 5 and 6 have upper bound zero on the inactive count $a$. If a ruling has at least two such labels, the colouring lemma gives $a=0$ on **all three lines**. Thus a positive lower bound on the remaining line makes the grid impossible. Otherwise the term for each of the three lines in the sum of maxima in (13) vanishes. In checking directions we can still use the original, possibly larger, caps.

Write $c_0(G)$ for the number of red lines in the rulings detected by this test. This can miss some rulings with three zero counts, which does not invalidate the bound. By the lemma, if $R$ is the total number of red lines, then

$$
\sum_G c_0(G)\le R.
$$

Set $\mu=27003$. Subtract $9\mu c_0(G)$ from the left side of the grid test (13). Thus we allow this much extra cell weight in $G$. In the point test, compensate by subtracting $3\mu r_p$ at $p$, where $r_p$ is the number of red lines through $p$. This compensates for at least the full allowance because $\sum_p r_p=3R$. We use no term involving a reference grid count.

## 2. Local tests and summation

Use the labels, $\theta_p(T)$ and the crossing bonuses in [the excess argument](excess.md). Take $L_p$ as in [the strengthened point test](incidence.md#2-two-local-improvements). With the new coefficients the point inequality is

$$
4Bm_p+\sum_{G\ni p}W(G,p)-\sum_{T\ni p}\theta_p(T)a_T
+\eta D_p^*+L_p-3\mu r_p>\alpha e_p+\beta.
$$

The [coefficient file](ruling/bound_coefficients.txt) starts with $\alpha,\beta,B,\eta,\tau,\mu$, then gives four triple bonuses, seven values of $U$ and the seven rows of $F$. The [cell table](ruling/bound_cells.txt) and [tip table](ruling/bound_tips.txt) use the previous formats. All coefficients are integers.

$$
\alpha=1210000,\quad \beta=-10180000,\quad B=43214,\quad
\eta=170802,\quad \tau=54033,\quad Q=\eta+6\tau=495000.
$$

As in (14), summing the first three terms over the points gives at most $9\mu\sum_G c_0(G)-S$, where $S$ is the spare capacity of the selected unused sides. Since $\sum_p L_p\le 6\tau D+S$, we obtain

$$
Q(22g-2036)=9g\alpha+99\beta
< QD+9\mu\left(\sum_G c_0(G)-R\right)\le QD.
$$

This is $D>22g-2036$, or $n>1061+2g$. If $g\le92$, then $D\ge0$ implies $n\ge1251$. If $g\ge93$, we have $n>1247$. At $g\ge94$ we even have $n>1249$, hence $n\ge1251$ by $3\mid n$. Thus $n=1248$ is possible under these bounds only when $g=93$.

## 3. Positive excess on a nonedge

We can improve the local test with no new variables. At $p$ let $P$ be the set of lines through $p$ with $C_T>0$. If $D_p^*>0$ and $P$ is a clique in $D_p$ (including sets of size zero or one), then

$$
\sum_{T\ni p}(E_T-C_T)\ge2.
$$

Indeed some nonedge $\{T,U\}$ has $\epsilon_{TU}>0$. At least one endpoint is outside $P$. That line has $C=0$ and positive $E$, hence $E\ge2$ by parity. Under this condition take $J_p=2\tau$ in the definition of $L_p$. Use the maximum with $2\tau D_p^*$ as before. No triple bonus needs to be added.

Use the [second coefficients](ruling/clique_coefficients.txt), [cell table](ruling/clique_cells.txt) and [tip table](ruling/clique_tips.txt). The parameters in the same order are

$$
\alpha=1870000,\quad\beta=-15710000,\quad B=63634,\quad
\eta=151710,\quad\tau=112215,\quad\mu=47397.
$$

The proof of §2 applies with $Q=825000$. Here $9\alpha\cdot93+99\beta=12Q$ and $45\alpha=102Q$. Hence

$$
5(D-12)>102(g-93),\qquad 5(n-1248)>6(g-93).
$$

For $g\ge93$ this gives $n>1248$, hence $n\ge1251$ since $3\mid n$. For $g\le92$, $n\ge2079-9g\ge1251$. If $n=1251$ then $g\in\{92,93,94\}$ and $D\in\{0,18,36\}$ respectively.

## 4. Reproduction

From this directory run the [standard-library Python check](ruling.py), or compile the [separate C++20 check](incidence/audit.cpp).

```sh
python -B ruling.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --ruling
```

Both implementations cover 587 seven-vertex graphs. Python uses 6,910 label assignments and lower bounds on partial assignments. C++ directly checks 325,484,332 assignments per certificate. There are 350 cell types. Of the 3,570 grid templates, 489 have a positive lower bound in a ruling forced to zero. Both checks cover the remaining 3,081 templates.

| Certificate | Python point lower bound | C++ minimum point margin | Minimum grid margin in both |
| --- | ---: | ---: | ---: |
| First | 132 | 1,783 | 461 |
| With the clique test | 3 | 698 | 386 |

The [colouring lemma](colour.md) and other graph reductions require no optimizer. Their use here has not been formalized in a proof assistant.

## 5. Another bound by ruling

The row colour counts used in the colouring lemma also give a bound on hits. We record it separately, since it is not required for the certificate above. Let $T_i,T_j,T_k$ be the three rows of $G$. The number of hits on $T_k$ in $G$ is at most

$$
\min(3a_k,\ a_i+a_j+a_k).
$$

The first bound follows by summing the three tip bounds. For a hit on $T_k$ with centre $p$ in row $T_i$, the other hit in $G$ is on row $T_j$. Its matched line in the other grid projects onto two points in row $T_j$ and the point $p$ in row $T_i$. Thus it is counted by $b_{ji}$ of [the colouring lemma](colour.md). This assignment is injective. The singleton projection recovers $p$, and $p$ with either nonadjacent point on that matched line determines the other grid. For centres in row $T_j$ use $b_{ij}$. Their sum is $a_i+a_j+a_k$. The same statement holds for columns.
