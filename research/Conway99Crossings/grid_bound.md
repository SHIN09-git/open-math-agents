# At most 107 grids in the absence of red lines

[中文](grid_bound.zh.md) · [Stronger bound of 105 using nine degree sequences](double_hits.md) · [Python check](grid_bound.py) · [C++20 check](grid_bound.cpp) · [Triangle pairs](README.md) · [Projections](patch.md)

**Theorem.** In a putative $\operatorname{srg}(99,14,1,2)$ call triangles lines and induced $3\times3$ rook graphs grids. Write $d_T$ for the number of grids containing line $T$ and $g$ for the total number of grids. If no line is red, meaning that no $d_T$ equals six, then

$$
\boxed{460g\le49676,\qquad g\le107.}
$$

The gap at 108 is just four since $460\cdot108=49680$. All calculations use integers. Sections 3 and 4 prove the local inequalities by hand. Section 5 gives optional checks. The four-line theorem, the vertex bound of eleven and the triangle-pair lower bounds are unnecessary here.

[Wu and Peng's preprint](https://doi.org/10.5281/zenodo.24834119) and their [companion repository v1.1.0](https://github.com/zxcipo753/conway99-symmetry-free-exclusions/tree/v1.1.0) give $g\le108$ and report an exclusion of red lines. With their exclusion, 107 applies to every putative Conway graph. We have not independently replayed the external six-prism computation.

## 1. Counting crossings by rows and columns

Adjacent vertices have one common neighbour and distinct nonadjacent vertices have two. The neighbours of $p$ induce seven independent edges. Let $D_p$ be the graph on the seven lines at $p$ in which two lines are adjacent if they share a grid. Two intersecting lines determine at most one grid. Every exterior vertex sees exactly one vertex in a grid. See [Section 1 of the basic count](README.md).

The degree of $T$ in $D_p$ equals $d_T$ for each $p\in T$. Degree five is impossible. The 36 exterior neighbours of $T$ fall into three groups according to which vertex of $T$ they see. Each group consists of six adjacent pairs and between any two groups the edges form a perfect matching. Each grid containing $T$ uses a pair from each group, closed under the matchings. After five grids the three remaining pairs and their matchings form either a triangular prism or $K_{3,3}$. The former gives a sixth grid and the latter gives a pair with three common neighbours. Thus the hypothesis gives $d_T\le4$.

Let $e_p$ denote the number of edges of $D_p$, $m_p$ the number of unordered disjoint edge pairs there and $M=\sum_p m_p$. Then

$$
\sum_p e_p=9g,\qquad m_p=\binom{e_p}{2}-\sum_{T\ni p}\binom{d_T}{2}.
$$

Each such edge pair gives two grids crossing at $p$. In each grid the four vertices nonadjacent to $p$ form a square. The two squares are joined by a perfect matching. Choose opposite edges that still form opposite edges under that matching. Count one hit on each line obtained by completing the four selected edges to triangles. There are $4M$ hits. In each participating grid a crossing hits the two rows or the two columns missing the centre.

Write $h_G(T)$ for hits on $T$ in $G$. Let $a_T$ count vertices in each of the three groups above that do not lie on a triangle across the groups. Each grid on $T$ uses two active vertices per group, so $a_T\le u_T=12-2d_T$. For the parallel class $R$ of $T$ in $G$, the [tip count](README.md) and [projection inequality (22)](patch.md) give

$$
h_G(T)\le 3a_T,\qquad
\sum_{G\supset T} h_G(T)\le3\min(2,d_T)a_T,\qquad
h_G(T)\le\sum_{U\in R} a_U. \tag{1}
$$

For the first two bounds, a triangle pair can occur at most twice, using different grids on each side. For the third, denote the other two rows by $U,V$. A crossing hitting $T$ has centre on $U$ or $V$ and uses an exterior line projecting to these two rows with one of the two projections repeated. There are at most $a_T+a_U+a_V$ such lines and none is reused in this count. The column version follows by transposing.

Count unused hits inside each grid only on lines of degree at most two. Define

$$
L_G=\sum_{\substack{T\subset G\\ d_T\le2}}(3u_T-h_G(T)),\qquad
\Phi_p=\sum_{T\ni p}\min(2,d_T)u_T-4m_p.
$$

Every term of $L_G$ is nonnegative. For $d_T\le2$ the sum of $3u_T$ over grids on $T$ equals $3\min(2,d_T)u_T$. The other lines have nonnegative total unused capacity by (1). Therefore

$$
\sum_G L_G\le\sum_p\Phi_p. \tag{2}
$$

## 2. Four weights and the global sum

At a cell $p\in G$, let $i,j$ be the row and column degrees and let $e=e_p$. Use the following symmetric weights $w(i,j,e)$. All other types have weight zero.

| Degrees | $e\le9$ | $e=10+t,\ t\ge0$ |
| --- | ---: | ---: |
| $1,2$ | $-60$ | $-60$ |
| $2,2$ | $44$ | $20-24t$ |
| $2,3$ | $-8$ | $-28-24t$ |
| $2,4$ | $0$ | $-20t$ |

Denote this weight by $w(G,p)$ and put $W_p=\sum_{G\ni p} w(G,p)$. The two local inequalities are

$$
460e_p+21\Phi_p-W_p\le4516,\qquad
\sum_{p\in G}w(G,p)\le21L_G. \tag{3}
$$

Sum over vertices and grids. By (2), $\sum_p W_p\le21\sum_p\Phi_p$, so $460\cdot9g\le99\cdot4516$. This gives $460g\le49676$ and the stated integer bound.

## 3. Point inequality

Write $n_j$ for the number of vertices of degree $j$ in $D_p$. Denote the edge counts with degree pairs $12,22,23,24$ by $x,u,y,z$, respectively. Then

$$
x+2u+y+z=2n_2,\qquad x\le n_1,\qquad y\le3n_3.
$$

Substitution for $m_p$ gives $\Phi_p=56+14e-2e^2-8n_0-4n_1-2n_3$. We must prove that

$$
S=4516-460e-21\Phi_p+W_p
=(10-e)(334-42e)+168n_0+84n_1+42n_3+W_p
$$

is nonnegative.

**For $e\le9$**, $W_p=44u-60x-8y$, so

$$
S\ge(10-e)(334-42e)+168n_0+24n_1+18n_3+44u.
$$

* If $e\le7$ all terms are nonnegative. For $e=8$ the first term is $-4$. Only degrees two and four need consideration in the remaining case. There are six vertices of degree two and one of degree four, forcing $u=4$.
* For $e=9$ the first term is $-44$. We need only $n_0=u=0$ and $24n_1+18n_3<44$. By parity $(n_1,n_3)$ can only be $(0,0),(1,1),(0,2)$.
* In the first case, the five degree-two vertices have ten edge ends that cannot all go to the two degree-four vertices. In the second case only $x=1,y=3$ could give negative slack, using up all the edges at degrees one and three. The three degree-two vertices have just two ends left while the degree-four pair needs at least six outside ends. In the third case only $y=6$ could fail. This leaves two ends at the four degree-two vertices, insufficient for the unique degree-four vertex.

**For $e=10+t$**, $0\le t\le4$. Substitute $z=2n_2-x-2u-y$ and $2n_2=8-2t-4n_0-3n_1-n_3$. Using $(20t-60)x\ge-60n_1$, we get

$$
\begin{aligned}
S\ge{}&82t^2-74t+(168+80t)n_0+(24+60t)n_1\\
&+(42+20t)n_3+(20+16t)u-(28+4t)y .
\end{aligned}
$$

* For $t\ge2$ the first two terms sum to at least 180. Since $y\le2n_2\le4$, the negative term has magnitude at most 176.
* For $t=1$ the constant term is eight. If $n_3=0$ then $y=0$. If $n_3=1$ then $n_1\ge1$ and $y\le3$. If $n_3\ge2$ then $y\le6-n_3\le4$, so the slack is at least $8+2\cdot62-4\cdot32=4$.
* For $t=0$, $y\le2n_2$ gives $S\ge280n_0+108n_1+70n_3-224$. If $n_3=0$ use $y=0$ directly. By parity, the only cases left have $n_0=0$ and $(n_1,n_3)=(1,1)$ or $(0,2)$.
* The first has degree sequence $1223444$. Only $x=1,y=3$ could have negative slack. This would exhaust all ends at degrees one, two and three, leaving three vertices that cannot all have degree four. The second sequence is $2223344$. The two degree-four vertices require at least six external ends, leaving at most six of the twelve ends at the other five vertices to be paired among themselves. Thus $y\le3$, which suffices.

## 4. Grid inequality

Write the row and column degrees as nondecreasing triples $R,C$. For a triple $U$, write $x_U,y_U,z_U$ for the numbers of twos, ones and threes, respectively. Set

$$
A_U=\sum_{i\in U,\ i\le2}\left[3(12-2i)-\sum_{j\in U}(12-2j)\right]_+,\qquad A=A_R+A_C,
$$

where $[v]_+=\max(v,0)$ and terms are counted with multiplicity. By (1), $L_G\ge A$. Put $t_p=e_p-10$. The number of crossings involving $G$ at cell $p$ is $e_p+1-i-j$, since we count the edges of the point graph disjoint from the edge of this cell. Each contributes two hits to $G$. Subtracting all hits gives a second lower bound

$$
L_G\ge B-2\sum_{p\in G}t_p,\qquad
B=30(y_R+y_C)+24(x_R+x_C)-198+6\left(\sum_{i\in R}i+\sum_{j\in C}j\right). \tag{4}
$$

If $x_Rx_C=0$ no cell has positive weight. Otherwise take the maximum of each weight over all $e$. For the bound $21A$ to suffice it is enough to have

$$
44\le \frac{21A_R}{x_R x_C}+\frac{60y_R+8z_R}{x_R}
      +\frac{21A_C}{x_R x_C}+\frac{60y_C+8z_C}{x_C}. \tag{5}
$$

As $x_R,x_C\le3$, the contribution from $U$ on the right is at least $f(U)=(7A_U+60y_U+8z_U)/x_U$. Only ten triples contain a two.

| $U$ | 112 | 122 | 123 | 124 | 222 | 223 | 224 | 233 | 234 | 244 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $A_U$ | 4 | 4 | 6 | 10 | 0 | 4 | 8 | 4 | 6 | 8 |
| $f(U)$ | 148 | 44 | 110 | 130 | 0 | 18 | 28 | 44 | 50 | 56 |

If either triple lies outside $222,223,224$, inequality (5) follows. If both are in $223,224$ then $x_R=x_C=2$, so each contributes at least 25 in (5). This leaves three cases up to transposition.

For $0\le s\le21$, combining $L_G\ge A$ with (4) reduces the check to

$$
\sum_{i\in R,j\in C}\max_{0\le e\le14}\{w(i,j,e)+2s(e-10)\}
\le (21-s)A+sB. \tag{6}
$$

At $s=12$ the maxima for $22,23$ are $20,-28$. At $s=10$ the maxima for $22,24$ are $24,0$. Substitution gives the following values.

| $R$ | $C$ | $A$ | $B$ | $s$ | LHS of (6) | RHS of (6) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 222 | 222 | 0 | 18 | 12 | 180 | 216 |
| 222 | 223 | 4 | 0 | 12 | 36 | 36 |
| 222 | 224 | 8 | 6 | 10 | 144 | 148 |

This proves both inequalities in (3). $\square$

## 5. Independent checks

Section 1 invokes graph-theoretic arguments about crossings and projections. The programs check only the numerical inequalities in Sections 3 and 4 and the final rounding. Run either route in this directory with its standard library.

```sh
python3 -B grid_bound.py
g++ -std=c++20 -O3 grid_bound.cpp -o grid_bound
./grid_bound
```

[Python](grid_bound.py) enumerates degrees and the four edge counts, allowing extra profiles. Delete the degree-two vertices and consider the remaining $r$ originally positive vertices. If $v_i$ ends are left in the original degree class $i$, then $v_i\le(r-1)n_i$ and $2v_i\le\sum v_j+n_i(n_i-1)$. Indeed, at most $n_i(n_i-1)$ ends can be paired within the class, and the rest need partners elsewhere. The script checks 301 profiles and 210 grid templates.

[C++20](grid_bound.cpp) iterates over all $2^{21}$ labelled seven-vertex graphs and counts disjoint edge pairs by bit masks. All 1,052,793 graphs of maximum degree at most four pass. Of these, 16,800 attain equality in the point inequality. On the 4,096 ordered row and column assignments, the program tries $s$ from zero to twenty-one and requires only that some value works. Thus it first finds $s=11$ on $222,222$, for which the table uses $s=12$ to match the next row.
