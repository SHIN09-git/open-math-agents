# At most 109 grids with red lines allowed

[中文](red_bound.zh.md) · [Stronger bound of 107 with red lines allowed](grid107.md) · [Degree sequences](red_bound.py) · [Edge sets](red_bound.cpp) · [Repeated tips](double_hits.md) · [Index](README.md)

**Theorem.** If an $\operatorname{srg}(99,14,1,2)$ exists, the number $g$ of its induced $3\times3$ rook graphs (grids) satisfies

$$
\boxed{g\le109.}
$$

A triangle is a line. Lines lying on six grids, called red lines, are allowed. The proof checks seven-vertex graphs and row and column types. It uses neither the [four-line theorem](clique/README.md) nor the [single-point bound](density/README.md) nor an external exclusion of red lines.

[Wu and Peng](https://doi.org/10.5281/zenodo.24834119) and their [companion code](https://github.com/zxcipo753/conway99-symmetry-free-exclusions/tree/v1.1.0) report a stronger bound of 108 and the exclusion of red lines. Their six-prism computation has not been rerun here. The purpose of 109 is to give an independent argument with small finite checks while allowing red lines. With no red lines, [a separate argument](double_hits.md) gives 105.

## 1. Counting repetitions at tips

We use the [basic count](README.md) and [Sections 1–3 of the repeated-tip argument](double_hits.md). Here are the objects and facts needed.

- The vertices of $D_p$ are the seven lines through $p$, two adjacent when they belong to a common grid. Each edge determines its grid uniquely. The degree $d_T\in\{0,1,2,3,4,6\}$ of a line is the number of grids containing it. Two nonadjacent vertices of degree four have no common nonneighbour among the other five vertices.
- Write $e_p,m_p$ for the numbers of edges and unordered pairs of disjoint edges, $n_2(p),r_p$ for the numbers of vertices of degrees two and six, and $c_p$ for the number of nonedges with at least two common neighbours. If there are $R$ red lines, then $\sum_p e_p=9g$ and $\sum_p r_p=3R$.
- Each pair of disjoint edges determines two crossing grids. In the matching between their far squares, choose two opposite edges that map to opposite edges. This gives two pairs of disjoint lines with exactly two edges between the lines in each pair. Make the choice once per crossing and count one hit on each of the four lines. On a line $T$, the point missed by the joining edges is its tip $q$. For fixed $(T,q)$ write $h(T,q)$ for the number of hits and $a_T$ for the number of potential partner lines. We have $a_T\le u_T=12-2d_T$. A pair can be chosen at most twice and both grids must change for a second occurrence.

Thus $h(T,q)\le\min(2,d_T)u_T$. Put

$$
\begin{aligned}
\Phi_p&=\sum_{T\ni p}\min(2,d_T)u_T-4m_p,\\
L&=\sum_p\Phi_p
=\sum_{q,T\ni q}\bigl(\min(2,d_T)u_T-h(T,q)\bigr)\ge0.
\end{aligned}
$$

For $d_T=2$, group the second occurrences at $(T,q)$ by the opposite tip $p$. The two centres $s,t$ are the two common neighbours of $p,q$. They lie one each on the two lines through $q$ that span grids with $T$. Thus there are at most four positions for $p$. At each position at most two lines $U,V$ through $p$ can each be chosen twice with $T$. When both occur, charge one repetition to $p$. There is at most one charge for a given $(T,q,p)$.

Let $b(T,q)$ count these repetitions over the four positions and let $B_p$ count all charges received at $p$. Since $h(T,q)\le a_T+4+b(T,q)\le12+b(T,q)$,

$$
L\ge4\sum_p n_2(p)-\sum_p B_p,\qquad B_p\le2c_p. \tag{1}
$$

For the second inequality see [Section 2 of the repeated-tip argument](double_hits.md). The lines $U,V$ are nonadjacent in $D_p$ with two distinct common neighbours, the lines containing $ps,pt$. The two points of $T$ other than $q$ form a diagonal of the four corners for $U,V$. Each diagonal that is an edge determines $T,q$ uniquely.

## 2. A correction at an intersection of red lines

Call two points of $G$ opposite if they differ in both row and column. If the row and column of $G$ through $p$ are both red, let $I(p,G)$ be twice the number of opposite points where **at least one of the two grid lines is not red**. Otherwise set $I(p,G)=0$. With $r$ red rows and $s'$ red columns,

$$
I_G=\sum_{p\in G}I(p,G)=2rs'\bigl(4-(r-1)(s'-1)\bigr).
$$

Put $\gamma_p=\binom{r_p}{2}\mathbf1_{\{e_p\ne11\}}$. We claim

$$
B_p+\sum_{G\ni p}I(p,G)\le2c_p+8\gamma_p. \tag{2}
$$

Each pair of intersecting red lines determines one grid, and $I(p,G)\le8$. If $e_p\ne11$, equation (1) gives (2) directly. If $r_p<2$ there is no correction.

Suppose now $e_p=11$ and $A,B$ are two red lines through $p$. The edges incident with these two vertices already number $6+6-1=11$. The remaining five vertices are independent of degree two, so $c_p=10$. Let $G$ be the grid on $A,B$. For every charge to $p$, the two lines $U,V$ are among those five, and their only common neighbours are $A,B$. Hence one centre is on $A$ and the other on $B$. Their unique common neighbour other than $p$ is the opposite point $q$ in $G$.

The lines containing $qs,qt$ are now the row and column of $G$ at $q$. They are adjacent in $D_q$ and $T$ is a common neighbour. There are at most five possibilities for $T$. If the two grid lines are not both red, one has degree at most four. Its edge to the other leaves at most three possibilities for $T$. Summing over the four opposite points gives $B_p\le20-I(p,G)$, proving (2).

Equations (1) and (2) give

$$
\sum_p \bigl(\Phi_p-4n_2(p)+2c_p+8\gamma_p\bigr)\ge\sum_G I_G. \tag{3}
$$

## 3. Counting the same cell in two ways

Split the positive degrees into $X=\{1,2\}$, $Y=\{3,4\}$ and $Z=\{6\}$. In a triple $D$ of parallel lines in $G$, let $x,y,z$ count the three classes, respectively. Define

$$
A_G=\sum_{D}x(8z+2y),\qquad C_G=\sum_D z\mathbf1_{\{z\ge2\}},
$$

summing over the row triple and the column triple. By the [colouring lemma](colour.md), each red line is parallel to another red line in at most one grid, so $\sum_G C_G\le R$. We also have

$$
\sum_G A_G\le L. \tag{4}
$$

Indeed, let $h_G(T)$ count the hits on $T$ within $G$ over its three tips. For a line of class $X$, its contribution to $L$ is exactly $\sum_{G\supset T}(3u_T-h_G(T))$. By [the row and column projection (22)](patch.md), for $T\in D$ we have $h_G(T)\le\sum_{U\in D}a_U\le\sum_{U\in D}u_U$. Writing $D_X$ for the lines of class $X$ in $D$,

$$
\sum_{T\in D_X}(3u_T-h_G(T))
\ge (3-x)\sum_{T\in D_X}u_T-x\sum_{U\in D\setminus D_X}u_U
\ge (3-x)8x-6xy=x(8z+2y).
$$

Here $u_T$ is at least eight on $X$, at most six on $Y$ and zero on $Z$. All other lines contribute nonnegative amounts to $L$, proving (4).

In the order $X,Y,Z$ give each cell the following symmetric weight according to its row and column classes

$$
w=\begin{pmatrix}
-4&-17&34\\
-17&-5&10\\
34&10&66
\end{pmatrix}.
$$

Let $W_p$ sum these weights over the edges of $D_p$ by endpoint classes and let $W_G$ sum them over the nine cells of $G$. Both sums count point-grid incidences, so $\sum_p W_p=\sum_G W_G$.

## 4. Integer inequalities and reproduction

The two local inequalities are

$$
\begin{aligned}
329e_p+5\Phi_p+11\bigl(\Phi_p-4n_2(p)+2c_p+8\gamma_p\bigr)+34r_p-W_p&\le3289,\\
W_G&\le5A_G+11I_G+102C_G.
\end{aligned} \tag{5}
$$

For the first, check seven-vertex graphs with no degree five and the degree-four restriction in Section 1. For the second, check the classes of the three rows and three columns. Optimization helped find the weights. Verification uses only integers.

| Object | Python enumeration | After restoring labels | C++20 direct check | Labeled equality cases |
| --- | ---: | ---: | ---: | ---: |
| Seven-vertex graph | 11,657 of 12,418 retained | 1,106,813 | 1,106,813 | 3,150 |
| Grid | 55 class patterns | 15,625 | 15,625 | 400 |

[Python](red_bound.py) fixes a nondecreasing degree sequence and chooses higher-numbered neighbours one vertex at a time. It computes $m=\binom e2-\sum_i\binom{d_i}2$. The multiplicity for a fixed degree order is $7!/\prod_i n_i!$, with $n_i$ the number of vertices of degree $i$. There are ten multisets of three classes for each triple of parallel lines, so exchanging rows and columns leaves $\binom{11}2=55$ cases. [C++20](red_bound.cpp) goes through all $2^{21}$ graphs and counts disjoint edge pairs directly. It also tests $5^6$ ordered assignments of degrees and counts opposite points explicitly. For $e=9,10,11,12$ both checks give minimum margins $0,5,8,0$ in the first inequality.

```sh
python3 -B red_bound.py
g++ -std=c++20 -O3 red_bound.cpp -o red_bound
./red_bound
```

Finally sum (5) over points and grids, respectively. The $W$ terms cancel. Equations (3), (4) and $3\sum_G C_G\le\sum_p r_p$ make the total contribution apart from $329\sum_p e_p$ nonnegative. Thus

$$
329\cdot9g\le99\cdot3289,\qquad
329g\le36179<36190=329\cdot110.
$$

Since $g$ is an integer, $g\le109$. $\square$
