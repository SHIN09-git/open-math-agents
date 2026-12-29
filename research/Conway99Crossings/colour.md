# Parallel red lines and ternary colourings

In a putative $\operatorname{srg}(99,14,1,2)$ call a triangle a **line**, an induced $3\times3$ rook graph a **grid**, and a line in six grids **red**. A **ruling** is the set of three rows or the set of three columns of a grid.

Write $a_T$ for the number of inactive points in each fiber at $T$. Equivalently, $3a_T$ counts lines disjoint from $T$ with exactly two joining edges. A red line has $a_T=0$.

**Proposition.** In any ruling, if two lines have $a=0$, the third does as well. Any line with $a=0$ belongs to at most one such ruling. In particular, **each red line is parallel to another red line in at most one grid**.

Let $R$ be the number of red lines. In each grid $G$ let $c(G)$ count the red lines in rulings containing at least two lines with $a=0$. Then $\sum_G c(G)\le R$. In particular the number $F$ of rulings with all three lines red satisfies $3F\le R$. A grid with six red lines contributes two to $F$.

The proof uses only the [grid geometry in §1](README.md) and elementary counts. It does not use the numerical certificates. See the [Chinese version](colour.zh.md).

## 1. Colouring by rows

Colour the 99 points by elements of $\mathbb F_3$. We require the colours on each line to sum to zero, equivalently, to be all equal or all different. Such colourings are closed under subtraction.

For the moment take any grid $G$ with rows $T,U,V$. Give them colours $0,1,2$, respectively. A point outside $G$ takes the colour of its unique neighbor in $G$. Each colour class has size $3+3\cdot10=33$.

A line in $G$ has constant or distinct colours. A line meeting $G$ in one point is monochromatic. A disjoint line with colour $i$ twice and $j\ne i$ once has exactly two joining edges to row $i$. Let $b_{ij}$ count these lines. Thus $\sum_{j\ne i} b_{ij}=3a_i$, where $a_i$ is the inactive count of row $i$.

Each colour class induces exactly 78 edges. It contains three row edges, 30 edges from the row to exterior points, 15 mate edges within the three fibers of ten exterior points each, and 30 matching edges between these fibers. The matchings restrict to these ten points because the two other grid rows are matched to themselves across the fibers. It follows by regularity that each pair of colours has 153 edges between the classes, since each class sends $33\cdot14-2\cdot78=306$ edges to the other two.

If $L$ lines have three different colours, then $153=L+2(b_{ij}+b_{ji})$ for every pair of colours. Each edge lies on a unique line. Therefore all three sums $b_{ij}+b_{ji}$ are the same, and adding them gives

$$
b_{ij}+b_{ji}=a_0+a_1+a_2,\qquad a_i\le2(a_j+a_k)\quad(\{i,j,k\}=\{0,1,2\}).
$$

The inequality uses $3a_i=b_{ij}+b_{ik}\le 2(a_0+a_1+a_2)$. In particular, two zero counts force a third. Whenever all three counts are zero, the colouring satisfies the line condition.

## 2. What happens at a shared row

Suppose two distinct grids have rulings $T,U,V$ and $T,U',V'$ with every line in these rulings having inactive count zero. Their intersection is $T$. Write $f,f'$ for the two colourings just constructed.

The set of colour zero for $f$ consists of $T$ and all 36 external neighbors of $T$ apart from the six points in $U\cup V$. The description for $f'$ omits $U'\cup V'$ instead. Thus 27 points have both colours zero. Each of the four cells with exactly one zero in the joint colour table has size 3.

Let $A$ be the adjacency matrix and put $b=\mathbf1_U-\mathbf1_V$, $b'=\mathbf1_{U'}-\mathbf1_{V'}$. Directly on and off the grid,

$$
A b=\mathbf1_{\{f=1\}}-\mathbf1_{\{f=2\}},
$$

and likewise for $b'$. The supports of $b,b'$ are disjoint, with no edges between them, since each point of $U'\cup V'$ already has its neighbor in $G$ on $T$. Using $A^2=12I-A+2J$, we find $(A b)^\top A b'=0$. The lower right $2\times2$ part of the joint table has every row and column sum 30. The last orthogonality forces its two diagonal entries to sum to the same value as its other two entries. The entire table is therefore

$$
\begin{pmatrix}
27&3&3\\
3&15&15\\
3&15&15
\end{pmatrix}.
$$

The colouring $f-f'$ has class sizes **57, 21, 21**.

## 3. A forbidden class distribution

For any colouring satisfying the line condition, let $L$ count lines with three different colours and let $u_p$ count such lines through $p$. In each class $X$ of size $x$,

$$
\sum_{p\in X}u_p=L,\qquad V_X=\sum_{p\in X}u_p^2,\qquad V=\sum_X V_X .
$$

At a point in $X$ there are $14-2u_p$ neighbors in $X$. At a point outside $X$ there are $u_p$. Consequently

$$
\begin{aligned}
\|A\mathbf1_X\|^2
 &=196x-56L+3V_X+V\\
 &=12x-(14x-2L)+2x^2.
\end{aligned}
$$

The second expression follows from the strongly regular identity. Rearranging and summing over the three classes gives

$$
3V_X+V=58L-2x(99-x),\qquad
V=29L-\tfrac13\sum_X x(99-x).
$$

For sizes $57,21,21$ this gives $V=29L-1890$, $3V_{57}=29L-2898$ and $3V_{21}=29L-1386$, where the subscript denotes the size of a class. By Cauchy–Schwarz, $L^2\le xV_X$. Thus

$$
(L-77)(L-126)\le0,\qquad L^2-551L+55062\le0.
$$

The first inequality gives $L\le126$. On that range the second polynomial is decreasing and is at least its value 1512 at 126. This is a contradiction. A given line belongs to only one ruling of each grid containing it, so the proposition follows. $\square$

## 4. A further structural consequence

If $G$ has three red rows, its 90 exterior points split into three colour classes of size 30. Each class is the disjoint union of five induced triangular prisms, with no edges between these prisms. Indeed the other five grids on its row partition these points into groups of six. A point of one group already has its unique neighbor in every other grid on the row, lying on the row itself.

Between any two of these six-point groups of different colours there is a perfect matching. A point of one group has no neighbor on the other group's row, so its unique neighbor in the corresponding grid belongs to the other group. The same argument in reverse proves bijectivity. This supplies a necessary structure for a single ruling of three red lines. The proposition above by itself does not exclude one such ruling.

The [bound on degrees of prism faces](parallel.md) shows that at most one of the five prisms of a given colour can have a triangular face on four grids. The ten degrees sum to at most 32.
