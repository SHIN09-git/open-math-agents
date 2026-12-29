# Excluding the four tables with two endpoint differences

[中文](endpoints.zh.md) · [Input](four58.txt) · [Standalone Python checker](endpoints.py) · [Grid bound](../nine.md)

There is a second way to finish the four tables from complement 58 in the [grid bound](../nine.md). Label the endpoints of just two lines through $p$, namely $T_4$ and $T_5$. In tables 3 and 4 these lines force the same partition of four corners into two pairs, which is impossible. Tables 1 and 2 leave 60 compatible pairs of sign assignments each. Every pair fails the joint row equations.

This argument covers only the four tables. It needs neither the pairwise common-neighbour tests on corners nor the two block choices used in the first proof. Place [`endpoints.py`](endpoints.py) and [`four58.txt`](four58.txt) in the same directory and run `python3 -B endpoints.py`. The program checks each input separately and uses only the Python 3.10+ standard library.

## 1. A zero sum from the endpoints

Suppose the graph is an $\operatorname{srg}(99,14,1,2)$ with adjacency matrix $A$. Write $T_i$, $0\le i\le6$, for the seven triangles through a fixed vertex $p$. Denote the other two vertices of $T_i$ by $a_i,b_i$. An endpoint on $T_i$ and one on $T_j$ have a second common neighbour besides $p$. The four choices give a set $X_{ij}$ of four corners. These 21 groups partition the 84 non-neighbours of $p$.

Put $u_i=\mathbf1_{a_i}-\mathbf1_{b_i}$ and $y_i=(A+I)u_i$. The vector $y_i$ vanishes at $p$ and the fourteen endpoints. In each $X_{ij}$ it takes the value $+1$ twice and $-1$ twice, according to which endpoint of $T_i$ the corner sees. It vanishes on groups whose labels omit $i$. We also write $y_i$ for its restriction to the corners.

Let $B$ be the adjacency matrix on corners and $R$ the input table. By the [local equations](../nine.md) each column $v$ of $R$, extended by zero on the other fifteen vertices, satisfies $Av=-4v$. Thus

$$
 y_i^\top v=u_i^\top(A+I)v=-3u_i^\top v=0,\qquad
 Ay_i=(A^2+A)u_i=(12I+2J)u_i=12u_i.
$$

On corners this gives three necessary conditions

$$
 \boxed{R^\top y_i=0,\qquad B y_i=0,\qquad BR=-4R.}
$$

The first uses just the signs and the table. The second says that every corner has equally many positive and negative neighbours. The third fixes the sum of the rows of $R$ at all twelve corner neighbours, including any with sign zero.

**Compatibility.** On $X_{45}$ the four possible pairs $(y_4,y_5)$ must occur once each. The two partitions into equal signs must therefore differ. Number the four corners $0,1,2,3$ in input order. The partner of 0, the other corner with the same sign, determines the entire partition.

## 2. Enumerating signs and testing the equations

For one line there are six groups with $\binom42=6$ sign choices each. Exchanging the endpoints reverses the signs in all six groups. Fix the first corner of the first group positive, test $6^6/2=23328$ assignments and retain those with $R^\top y_i=0$.

Within a group, identical rows can be permuted. Sort the (row, sign) pairs in each group and use the lexicographically smaller key under simultaneous sign reversal. We may take representatives independently on the two lines. Their only shared group $X_{45}$ has four distinct rows in each table. Elsewhere these permutations affect at most one line. The option `--all-rows` disables the identification of identical rows.

For $x\in X_e$ the number of its neighbours in $X_h$ is

$$
 m_{xh}=\begin{cases}
 2-R_x(h) & e=h,\\
 1-|e\cap h|-R_x(h) & e\ne h.
 \end{cases}
$$

Here $e,h$ are unordered label pairs. Each table is the final 924-digit field of one record. Read 21 groups in lexicographic order, four rows per group. Within each row read eleven digits in the order `02 04 13 15 25 26 34 36 45 46 56` and subtract four from each digit. Supply zeros in the other ten columns.

The formula specifies row sums and, in reverse, column sums. List every binary four-by-four matrix with those margins for $B_{eh}$. Diagonal blocks must be symmetric and loopless. The reverse block is the transpose.

First enforce $BR=-4R$ alone. From those domains test each representative separately with the additional equation $By_i=0$. Finally start from the same base domains and impose both sign equations for each compatible pair. In the joint test, choose a matrix from every block in the block row containing $x$ so that

$$
 \sum_{z\in N(x)\,\cap\,\bigcup_h X_h}
       (R_z,y_4(z),y_5(z))=(-4R_x,0,0).
$$

Only the row at $x$ affects each block's contribution. Split the blocks into two sets and form all partial sums on each side. Record every row choice occurring in a way to reach that partial sum. For complementary sums every recorded choice can occur in a solution. Delete matrices whose row never participates, restrict the transpose at the same time and revisit affected groups. Failure of any row rules out the current assignment. In a realization the actual matrices would witness every row equation and survive every deletion.

The program encodes a vector $v$ as $\sum_j 128^j v_j$ in a Python integer. The input entries have absolute value at most four. Each sign balance coordinate has absolute value at most $24\cdot4=96$. Each corner has twelve corner neighbours, so every coordinate of a row sum minus its target has absolute value at most $(12+4)\cdot4=64$. Both bounds are below 128. If the encoded integer vanishes, reducing modulo 128 and dividing by 128 successively proves that all coordinates vanish.

## 3. Counts

The last column counts surviving representatives by the partner of 0 in $X_{45}$, in order 1, 2, 3.

| Table | Line | Balanced | Representatives | Survive alone | By partner of 0 |
| ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 4 | 480 | 61 | 16 | 5, 7, 4 |
| 1 | 5 | 420 | 52 | 5 | 0, 0, 5 |
| 2 | 4 | 420 | 52 | 5 | 0, 0, 5 |
| 2 | 5 | 480 | 61 | 16 | 5, 7, 4 |
| 3 | 4 | 396 | 51 | 1 | 0, 1, 0 |
| 3 | 5 | 396 | 51 | 4 | 0, 4, 0 |
| 4 | 4 | 396 | 51 | 4 | 0, 4, 0 |
| 4 | 5 | 396 | 51 | 1 | 0, 1, 0 |

In tables 3 and 4 both lines require $\{0,2\}\mid\{1,3\}$, an immediate contradiction. In tables 1 and 2 there remain $(5+7)\cdot5=60$ compatible pairs each. Every pair fails the joint test.

With `python3 -B endpoints.py --all-rows`, tables 1 and 2 each require $(54+60)\cdot36=4104$ pair tests, all unsuccessful. In tables 3 and 4 one line has 12 surviving assignments and the other 36. Both still force the same partition.
