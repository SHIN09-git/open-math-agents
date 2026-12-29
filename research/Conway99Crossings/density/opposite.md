# At most ten repetitions at a point of degrees 2222446

[中文](opposite.zh.md) · [Repetitions](../double_hits.md) · [Corner equations](README.md) · [Python](opposite.py) · [C++20](opposite.hpp)

**Lemma.** In an $\operatorname{srg}(99,14,1,2)$ let $D_p$ be the graph on the seven lines through $p$, joining two lines when they lie in a grid. Let $c_p$ count its nonedges having at least two common neighbours. The number $B_p$ of repetitions defined below satisfies

$$
B_p\le 2(c_p-\delta_p),\qquad
\delta_p=\begin{cases}
1 & \text{if the degrees of }D_p\text{ are }2222446,\\
0 & \text{otherwise}.
\end{cases}
$$

[Section 2 of the double-hit argument](../double_hits.md) gives $B_p\le 2c_p$. This note lowers 12 to 10 in one case. It allows red lines and uses neither the four-line theorem, the point bound, nor any external exclusion of red lines.

## 1. Each repetition requires a diagonal edge

Fix the [choices at all grid crossings](../double_hits.md), one choice per crossing. Take a line $T$ on exactly two grids and a tip $q\in T$. Charge a repetition to $p$ if there are distinct lines $U,V$ through $p$ such that each of $T,U$ and $T,V$ has been selected twice with tips $q,p$. There are at most two such lines for any $(T,q,p)$. Count one repetition per such triple, so $\sum_p B_p=\sum_{T,q} b(T,q)$ over lines of degree two.

Label the lines through $p$ by $0,\ldots,6$. For $f=ij$, choose a non-$p$ endpoint on each of $i,j$ and take their common neighbour other than $p$. The four such corners form a set $X_f$, in a two-by-two array indexed by the two choices. Let $i,j$ label $U,V$. By the double-hit argument, $f$ is a nonedge counted in $c_p$, and $T\setminus\{q\}$ consists of two diagonally opposite corners of $X_f$ joined by an edge. This edge determines the third point $q$ of its triangle and thus $T$. Hence at most two repetitions use $f$.

The two crossing centres $s,t$ are precisely the common neighbours of $p,q$. The lines on $ps,pt$ are distinct common neighbours of $i,j$ in $D_p$. If these common neighbours are exactly $0,k$, then $q\in X_{0k}$ and $q$ sees both ends of the diagonal edge above.

## 2. Consequences of at least eleven repetitions

Suppose the degrees are $2222446$. Let 0 have degree six and let 1 and 2 have degree four. The latter must be adjacent since otherwise they would require six incidences with the four degree-two vertices, which have only four left. Take 3 and 4 adjacent to 2, and 5 and 6 adjacent to 1. The complement $F$ has edges

```text
13 14 25 26 34 35 36 45 46 56
```

Exactly six pairs contribute to $c_p$.

| Nonedge $f$ | Common neighbours | Group of the opposite tip $q$ |
| --- | --- | --- |
| $13,14,34$ | $0,2$ | $X_{02}$ |
| $25,26,56$ | $0,1$ | $X_{01}$ |

Assume $B_p\ge11$. All six pairs receive at least one repetition each, and at most one pair receives just one.

Write $h_f$ for the indicator of the nine points on the two lines and in $X_f$. Put $v_f=(3I-A+J/9)h_f$ and $r_f(x)=v_f(x)$. The [corner equations in Section 2](README.md) give $v_f=0$ for grids and

$$
\begin{aligned}
\sum_{f\ni i}v_f&=0,\qquad
\|v_f\|^2=7\sum_{x\in X_f}r_f(x),\\
r_f(x)&=\begin{cases}
2-|N(x)\cap X_f| & x\in X_f,\\
1-|e\cap f|-|N(x)\cap X_f| & x\in X_e,\ e\ne f .
\end{cases}
\end{aligned}
$$

Labels 1 and 2 give $v_{13}=-v_{14}$ and $v_{25}=-v_{26}$. Adding the equations for 3 and 4, then for 5 and 6, yields

$$
2v_{34}=2v_{56}=-(v_{35}+v_{36}+v_{45}+v_{46}). \tag{1}
$$

**All six groups have both diagonal edges.** A diagonal edge precludes every row or column edge by [Section 2 of the corner argument](README.md). Two repetitions require both diagonal edges, so the four own values $r_f$ are all 1 and the squared norm is 28. In each of the three equal-norm pairs above at least one member has two repetitions. The other must have the same norm and hence two edges as well.

**An opposite tip gives a negative entry.** In the indicated $X_{0k}$ we have $r_f(q)\le-1$ because $q$ sees two corners. If the same $q$ served both repetitions for $f$, it would see all four, giving $r_f(q)=-3$. But entries of each pair of opposite vectors are bounded above by 1 on the indicated group and hence below by $-1$. The four terms in parentheses in (1) are also at most 1 there, giving a lower bound of $-2$ for the remaining two columns. Thus two repetitions require distinct negative positions.

Since $0k$ gives a grid, $\sum_{x\in X_{0k}}r_f(x)=v_{0k}^\top v_f/7=0$. Four integers bounded above by 1 with sum zero and two negative entries must be a permutation of $-1,-1,1,1$. As soon as either of $13,14$ receives two repetitions, both columns have two negative entries on $X_{02}$. The same holds for $25,26$ on $X_{01}$. By swapping the two sides assume $56$ receives two repetitions. In addition to the six own profiles being all ones, impose just these lower bounds.

| Group | Required negative entries by column |
| --- | --- |
| $X_{01}$ | At least two each in $25,26,56$ |
| $X_{02}$ | At least two each in $13,14$ and at least one in $34$ |

## 3. No corner table meets the conditions

Apply the [row enumeration in Sections 2–4](README.md) directly to the ten edges of $F$ above. Choose an unordered multiset of four rows $R_x=(r_f(x))_{f\in F}$ per group. Impose Section 2, the seven line equations and the two moment conditions

$$
\Gamma_{ef}=\sum_{x\in X_e}r_f(x)=\Gamma_{fe},\qquad
\sum_x R_x^\top R_x=7\Gamma \quad(e,f\in F).
$$

The four rows sum to zero for $e\notin F$. Test $Av_f=-4v_f$ in two stages.

1. For a single corner $x\in X_e$ use just columns $13,25,34,35$. Choose the prescribed number of neighbours in every group $X_h$ from corners with positive reverse demand, excluding $x$ itself. Their sum in these four columns must equal $-4$ times the row at $x$ in these columns. At this stage different corners may make incompatible choices.
2. For whole groups enumerate $4\times4$ adjacency matrices with the prescribed row and column sums. Use the transpose in reverse and require internal blocks to be symmetric with zero diagonal. Delete a matrix if its contribution in some row cannot be completed to the required sum by choices in the other blocks. The blocks of an actual graph would support each other. Every remaining table loses all matrices of at least one block.

| Symmetric first moments | With a second-moment decomposition | Row tables | After single corners | After whole blocks |
| ---: | ---: | ---: | ---: | ---: |
| 187 | 81 | 2,374,040 | 2,859 | **0** |

This rules out $B_p\ge11$. $\square$

## 4. Reproduction

Run in this directory with standard libraries only. C++20 assigns the ten columns, checks outer products in 55 separate coordinates and recursively searches neighbour sums. Python 3.10+ eliminates down to columns $36,45,46,56$ and reconstructs the others, then checks all 55 outer product coordinates. Its interval tests use 12 bits per coordinate with offset 2048. The absolute difference is at most $84\cdot16+7\cdot4\cdot4=1456$, so no digit interferes with another. The single-corner test splits the sum into halves and uses radix 256. Coordinate differences are at most $12\cdot4+4\cdot4=64$ in absolute value, so successively reducing modulo 256 proves equality of codes is equivalent to equality of all coordinates.

```sh
python3 -B opposite.py
g++ -std=c++20 -O3 -Wall -Wextra -pedantic dense.cpp -o dense
./dense --opposite
```

Optionally use `--tables` for the tables passing the single-corner test, in the [format in Section 6](README.md). The comparison below retains duplicates. Both sorted files have 2,859 records and agree byte for byte.

```sh
python3 -B opposite.py --tables > python.log
./dense --opposite --tables > cpp.log
grep '^V ' python.log | LC_ALL=C sort > python.sorted
grep '^V ' cpp.log | LC_ALL=C sort > cpp.sorted
cmp python.sorted cpp.sorted
wc -l python.sorted
```
