# A transverse line has at most two transverse partners

[中文](partners.zh.md) · [Line counts](README.md) · [Covering theorem](density/cover.md) · [Arithmetic checks](partners.py)

In an $\operatorname{srg}(99,14,1,2)$ call a triangle a line. Two lines are **partners** if they are disjoint and joined by three edges. They form an induced triangular prism. Write $q(T)$ for the number of partners of $T$. Following [Wu and Peng](https://doi.org/10.5281/zenodo.24834119), call $T$ **transverse** if $q(T)=12$.

**Theorem.** Of the twelve partners of a transverse line, at most two are transverse. If there are two they are joined by one or three edges. Moreover, two disjoint transverse lines with no edges between them have exactly three common partners, all non-transverse.

The proof uses the strongly regular parameters. It needs no corner enumeration. Section 4 bounds the number of transverse partners of an arbitrary line by four. We also derive a necessary cycle structure for a partition into 33 transverse lines.

## 1. The 36 neighbours of a line

A vertex off a line $T$ has at most one neighbour on it by uniqueness of the common neighbour of an adjacent pair. Write $N(T)$ for the external neighbourhood and $W(T)$ for the other 60 vertices off $T$. The three vertices of $T$ give three branches of twelve vertices in $N(T)$. Each branch induces six disjoint mate edges. Between any two branches is a perfect matching. Indeed a vertex in one branch and the base of the other have one common neighbour on $T$ and must have another in the latter branch.

The partners of $T$ take one vertex from each branch and are pairwise disjoint by the matchings. If $T$ is transverse they partition $N(T)$, where the only edges are internal to the partners or mate edges. **A line disjoint from a transverse $T$ has $0,1$ or $3$ edges to $T$.** With two, the two endpoints in $N(T)$ are in different branches, so their edge is already in a partner. Its third vertex is forced.

For two disjoint lines $X,Y$ let $k$ count the edges between them. Using $A^2+A=12I+2J$ for the adjacency matrix and $\mathbf1_{N(X)}=(A-2I)\mathbf1_X$ gives

$$
|N(X)\cap N(Y)|=18-5k. \tag{1}
$$

If $X,Y$ have a common partner $T$, every edge between them is a mate edge in $N(T)$, so the unique common neighbour of its endpoints is on $T$. Different common partners are disjoint, hence **there is at most one if $k>0$**. The [missing-edge lemma](README.md) also forces a third mate edge if there are two, though we will only need the transverse case above.

## 2. Two anticomplete lines have at most three common partners

Here $X,Y$ are disjoint with $k=0$ and need not be transverse. Distinct common partners are anticomplete to one another. An edge between them would be a mate edge in both $N(X)$ and $N(Y)$, giving two common neighbours of its endpoints.

Suppose there are four common partners $F_1,\ldots,F_4$. Put

$$
M=3I-A+J/9,\qquad
h=2(\mathbf1_X+\mathbf1_Y)+\sum_{i=1}^4\mathbf1_{F_i},
\qquad v=Mh .
$$

Here $J$ is the all-ones matrix. The parameters give $M^2=7M$ and $M\mathbf1=0$. We have $\sum h_i=24$ and $h^\top h=36$. The internal edges of the six lines contribute 72 to $h^\top A h$ and the eight prism matchings contribute 96. All other edges contribute zero. Thus

$$
h^\top Mh=108-168+64=4,\qquad \|v\|^2=28,\qquad
\sum_z(v_z+1/3)(v_z-2/3)=28-22=6. \tag{2}
$$

Each $v_z$ is an integer minus $1/3$, so every summand is nonnegative. Six of the eighteen vertices in (1) are outside the four chosen partners. Each such vertex $z$ has $h_z=0$ and a neighbour of weight two on each of $X,Y$. Hence $v_z\le8/3-4=-4/3$ and its contribution to the last sum in (2) is at least two. The six contribute at least twelve, a contradiction.

**If both lines are transverse the bound is attained.** Write $m$ for the number of common partners. Of the twelve partners of $X$, each of the others contributes at most one vertex of $N(Y)$. By (1),

$$
18\le 3m+(12-m),\qquad m\ge3 .
$$

Thus $m=3$. Equality forces each of the other nine partners of $X$ to have exactly one edge to $Y$, and conversely.

## 3. The twenty lines on the other 60 vertices

Fix a transverse line $T$ and put $W=W(T)$. For $z\in W$, each vertex of $T$ has two common neighbours with $z$. Thus $z$ has two neighbours in each branch. These six vertices are independent since every edge in $N(T)$ already has its unique common neighbour in $T$ or $N(T)$.

Of the seven mate pairs in the neighbourhood of $z$, six therefore pair the six vertices with six in $W$. The last pair is in $W$ as well. This gives exactly one line through $z$ contained in $W$. **The twenty lines in $W$ partition it.**

For a transverse partner $F$ of $T$, let $\mathcal S_F$ be the set of partners of $F$ contained in $W$. Apart from $T$, all eleven partners of $F$ are disjoint from $T$. Only three vertices are in $N(F)\cap N(T)$ by (1). Hence

$$
|\mathcal S_F|\ge11-3=8 . \tag{3}
$$

Take two transverse partners $F,G$ of $T$. Suppose they are anticomplete. By the equality case of Section 2, every line of $\mathcal S_F$ has at least one vertex in $N(G)$, and conversely. Both sets are subsets of the twenty disjoint lines. If the intersection has size $b$, each shared line contributes three common neighbours, the others one each. Thus

$$
|N(F)\cap N(G)\cap W|
\ge (|\mathcal S_F|-b)+(|\mathcal S_G|-b)+3b
\ge16+b .
$$

But $T$ already accounts for three of the eighteen common neighbours, leaving at most fifteen in $W$.

So $F,G$ are joined by one or three edges. Their only common partner is $T$ by Section 1. The sets $\mathcal S_F,\mathcal S_G$ are disjoint. At most two disjoint sets of size at least eight fit among the twenty lines. Applying the prohibition on anticomplete partners at each of the three common partners in Section 2 shows that none of those three is transverse. This proves the theorem.

## 4. At most four transverse partners for an arbitrary line

**Lemma.** Any line $U$, transverse or otherwise, has at most four transverse partners.

First take anticomplete transverse lines $X,Y$. Of the twenty lines in $W(X)$, **exactly one other than $Y$ is anticomplete to $Y$**. Indeed the three common partners lie in $N(X)$, and the remaining nine partners of $Y$ each have one vertex in $N(X)$. Thus $W(X)$ contains no partner of $Y$. By (1), $Y$ has $36-18=18$ neighbours in $W(X)$. Each of the nineteen other lines contains at most one, leaving exactly one empty.

For a general $U$, put $a=12-q(U)$. There are $20+a$ lines in $W(U)$, which may intersect. To see this, let $b_z$ be the number of edges among the six neighbours of $z\in W(U)$ in $N(U)$. Of the seven mate pairs at $z$, exactly $b_z$ are in $N(U)$, $6-2b_z$ have one endpoint there, and the other $1+b_z$ are in $W(U)$. Of the 36 edges between branches, $3q(U)$ belong to partners. Each remaining edge has its unique common neighbour in $W(U)$, since any triangle in $N(U)$ containing a between-branch edge must be a partner. Mate edges have their common neighbour on $U$. This gives

$$
\sum_{z\in W(U)} b_z=3a,\qquad
\#\{\text{lines contained in }W(U)\}=(60+3a)/3=20+a .
$$

Suppose $U$ has five transverse partners $F_i$, so $a\le7$. As in (3), each $F_i$ has at least eight partners in $W(U)$, since that step needs only $F_i$ to be transverse. If two such families overlap, $F_i,F_j$ have another common partner besides $U$, so they are anticomplete and their families intersect in at most two lines.

On the five indices put an edge precisely when $F_i,F_j$ are anticomplete. If this graph has $b$ edges, bounding the union below by subtracting all pairwise intersections gives

$$
27\ge20+a\ge5\cdot8-2b,\qquad b\ge7 .
$$

Yet each edge is in at most one triangle by the first paragraph of this section. If there is a triangle, each of the other two vertices has at most one neighbour on it, giving at most $3+2+1=6$ edges. Otherwise take a vertex of maximum degree $\Delta$. Its neighbours are independent, so all edges meet their complement and there are at most $(5-\Delta)\Delta\le6$ edges. This proves the lemma.

## 5. A possible partition into 33 transverse lines

Suppose 33 disjoint transverse lines partition the graph. Draw an edge in a graph $H$ on the lines for each partnership. The theorem gives $\Delta(H)\le2$. Of the $99\cdot14/2=693$ edges, exactly 594 are between lines of the partition. Thus

$$
594\le\binom{33}{2}+2|E(H)|\le528+66=594 .
$$

Both inequalities are equalities. Every pair of lines is joined by at least one edge and $H$ is a union of cycles.

Let $B$ have the indicators of these lines as columns. Each diagonal entry of $B^\top MB$ is four, and each off-diagonal entry is $1-k$. Therefore

$$
B^\top MB=4I-2A_H .
$$

For a cycle of $m$ lines with union $C$, summing over its entries gives $\mathbf1_C^\top M\mathbf1_C=0$. As $M^2=7M$ this implies $M\mathbf1_C=0$. Each vertex $z$ has exactly

$$
3\mathbf1_C(z)+m/3
$$

neighbours in $C$, forcing $3\mid m$. This necessary condition leaves open the possibility of such a partition.

Run `python -B partners.py` to check the arithmetic of (1)–(3) and Sections 4–5. The graph-theoretic arguments above are by hand.
