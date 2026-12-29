# Four lines through a point cannot pairwise span grids

[中文证明](README.zh.md) · [Triangle counts](../README.md) · [Enumeration](covers.cpp) · [Principal minors](finish.py) · [Cycle enumeration](cycles.cpp) · [Integer witnesses](forms.cpp)

**Theorem.** In a putative $\operatorname{srg}(99,14,1,2)$ call a triangle a line and an induced $3\times3$ rook graph a grid. For a vertex $p$, let $D_p$ have the seven lines through $p$ as vertices, with adjacency meaning that the two lines lie in a common grid. Then

$$
\boxed{\omega(D_p)\le3.}
$$

The obstruction concerns the grid relation on lines. Four pairwise adjacent vertices of $D_p$ would determine six distinct grids through $p$. These grids force a disjoint union of cycles on twelve corners. Common-neighbour counts then restrict the possible induced graphs on 51 vertices to 192 candidates in the enumeration below. All violate a spectral condition.

The proof uses finite enumeration and assumes no symmetry of the ambient graph. Two implementations use only standard libraries.

## 1. A forced graph of degree two

Every edge lies in exactly one triangle, so the fourteen neighbours of $p$ form seven disjoint pairs. We call the two vertices of each pair the endpoints of its line through $p$. Choose one endpoint on each of two distinct lines. They are nonadjacent and have one common neighbour besides $p$. Call it a corner. It is nonadjacent to $p$, since every vertex in the neighbourhood of $p$ has degree one there.

Each corner has exactly two neighbours in that neighbourhood. They belong to different lines since a pair on one line already has $p$ as a common neighbour. Thus the four corners per pair of lines are all distinct and account for all $21\cdot4=84$ non-neighbours. When two lines span a grid, their four corners form the square of vertices opposite $p$ in that grid. The grid is unique.

**Each vertex outside a grid sees exactly one vertex in it.** The common-neighbour counts for every pair in the grid are filled internally. An outside vertex therefore sees at most one grid vertex. The $9\cdot10$ outgoing edges account for all 90 outside vertices. This property also underlies [Davis's grid count](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/grid_intersections.md) and the [crossing argument](https://itsdavis.com/solved-conjectures/docs/conway-99-crossings/proof/).

Suppose that four lines form a clique in $D_p$. Write $S$ for those four lines and $T$ for the other three. Group corners by the lines of their two endpoints.

| Set | Lines | Size | Neighbours in $X$ | In $Y$ | In $Z$ |
| --- | --- | ---: | ---: | ---: | ---: |
| $X$ | Both in $T$ | 12 | 2 | 4 | 6 |
| $Y$ | One in each | 48 | 1 | 8 | 3 |
| $Z$ | Both in $S$ | 24 | 3 | 6 | 3 |

For the last column, $Z$ consists of six squares indexed by the six pairs from $S$. A vertex of $X$ sees one vertex in each square. A vertex of $Y$ already sees an endpoint in three of the grids and sees one corner in each of the other three. A vertex of $Z$ sees two neighbours in its own square, none in the four squares with an index in common, and one in the complementary square. In particular, **the edges between complementary squares form a perfect matching**.

Fix a corner $v$ seeing $t$ endpoints on lines of $T$ and $a,b,c$ vertices in $X,Y,Z$ respectively. Count common neighbours of $v$ with each of the six endpoints on $T$. Of the $12-t$ incidences, $t$ are accounted for by the pairing of endpoints. Each neighbour in $X$ contributes two and each in $Y$ one. Thus

$$
a+b+c=12,\qquad 2a+b=12-2t,\qquad a=c-2t.
$$

This proves the table. In particular $X$ induces disjoint cycles. Let $H$ be the graph induced by $p$, the six endpoints on $T$ and $X$. No assumption was made about which pairs from $T$ span grids.

## 2. Nineteen vertices and six partitions

Any induced subgraph $F$ must satisfy, for all distinct $u,v$,

$$
|N_F(u)\cap N_F(v)|+[u\sim v]\le2. \tag{40}
$$

Enumerate simple 2-regular graphs on $X$, add the known edges of $H$ and impose (40). Take one representative under permutations of the three lines of $T$ and independent swaps of the two endpoints of each. These are relabelings.

By the table, each $z\in Z$ defines a triple $B_z=N(z)\cap X$. The four triples from one square partition $X$. For distinct $x,y\in X$, the number of triples containing both, with multiplicity, must be

$$
q(x,y)=2-[x\sim y]-|N_H(x)\cap N_H(y)|. \tag{41}
$$

Indeed each member of $Y$ sees just one corner of $X$, and the endpoints on $S$ see none. Every common neighbour outside $H$ therefore lies in $Z$. This extends the [earlier twelve-corner calculation](../resolution.md) to all possible supports $H$, requiring all six partitions to admit square arrangements.

Check $|N_H(v)\cap B_z|+[v\in B_z]\le2$ for every $v\in H$. Form partitions into four such triples, trying the three choices of opposite cells. If $x\in X$ already sees two vertices in a triple, its own cell must be opposite that triple's cell. Otherwise an edge or an additional common neighbour violates (40).

Now select a multiset of six partitions meeting the quotas (41). Choose a pair with positive remaining quota and try every partition containing that pair and exceeding no quota. Repetitions are allowed. Each choice uses twelve pairs, and the quotas sum to 72. Output each multiset once.

## 3. Matching squares and recovering endpoints

The six squares correspond to the edges of a complete graph on $S$. Try all pairings of the squares into three complementary pairs, all oppositions within squares, and all $4!$ matchings between the members of each pair.

The [Python check](finish.py) numbers the cells of each square from 0 to 3. The possible opposition maps are $i\mapsto i\oplus k$, with $k=1,2,3$ and $\oplus$ denoting bitwise XOR. Take two complementary squares with triples $B_i,C_j$, opposition parameters $k,l$, and matching $i\mapsto m(i)$. Applying (40) to cells in the two squares gives

$$
|B_i\cap C_j|+[j=m(i)]+[j\notin\{m(i),m(i\oplus k)\}]
+[j\notin\{m(i),m(i)\oplus l\}]\le2.
$$

The last two terms count the possible two-step paths via a side in either square. For $x\in X$ and cell $i$ of the first square we also require

$$
|N_H(x)\cap B_i|+1-[x\in B_{i\oplus k}]+[x\in C_{m(i)}]\le2
$$

and symmetrically for the second square. The middle expression $1-[x\in B_{i\oplus k}]$ accounts for adjacency to $i$ or a common neighbour in a side cell.

Mark the members of each complementary pair with bits 0 and 1. The three squares incident with any one line of $S$ select one member of each pair, giving a three-bit word. Two lines share exactly one square, so their words have Hamming distance two. The four lines give either all even or all odd words. Try both.

Within a square, the two cells seen by one endpoint form a side. The two lines must use different axes. Choose an axis and a side for the first endpoint of each line in each of its three squares. In the first square incident with a line, fix the name of the endpoint seen by cell 0. Discard a choice if a corner already has three common neighbours with one endpoint or if the two axes in a square coincide.

All edges are now known on the $19+24+8=51$ vertices consisting of $H$, $Z$ and the endpoints on $S$. Check (40) on the entire induced graph $F$.

## 4. A negative principal minor

The adjacency matrix $A$ of the full graph satisfies $A^2+A=12I+2J$. Its eigenvalue on the constant vectors is 14 and its eigenvalues on their orthogonal complement belong to $\{3,-4\}$. Thus $4I+A$ is positive semidefinite and every candidate must satisfy

$$
4I+A_F\succeq0.
$$

[The first check](finish.py) uses fraction-free symmetric elimination on this integer matrix. With current pivot $d$ and previous nonzero pivot $e$ (initially one), replace the remaining entries by $(d a_{ij}-a_{ki}a_{kj})/e$. Check exact divisibility each time. A zero pivot is skipped only if the whole remaining row is zero. Each positive pivot gives a positive multiple of the Schur complement. By the Schur determinant identity each nonzero pivot is the principal minor on the preceding retained indices together with the current index. All 192 candidates have a negative principal minor.

[The second check](forms.cpp) finds an integer vector $w$ for each candidate and checks $w^\top(4I+A_F)w<0$ directly. It searches by multiplication by $14I-A_F$ followed by integer rescaling to coordinates of absolute value at most $10^6$. Only a strictly negative integer value certifies exclusion. Failure to find one raises an error. The sum of absolute terms of the quadratic form is bounded by $51\cdot18\cdot10^{12}$, within signed 64-bit arithmetic.

This contradicts the assumed four lines. $\square$

## 5. Reproduction and counts

Run in this directory. The first route uses C++20 and Python 3.10 or later. The second uses only C++20. Commands below use Bash.

```sh
g++ -O3 -std=c++20 covers.cpp -o covers
./covers > covers.txt
python3 -B finish.py covers.txt

g++ -O3 -std=c++20 cycles.cpp -o cycles
g++ -O3 -std=c++20 forms.cpp -o forms
./cycles > cycles.txt
./forms < cycles.txt
diff <(LC_ALL=C sort covers.txt) <(LC_ALL=C sort cycles.txt)
```

The two generators produce the same records, possibly in a different order. The first twelve integers on a line are adjacency masks on $X$, followed by six groups of four triple masks. The lowest bit represents corner 0. Number the lines in $T$ from 0 to 2. Corner $4i+2s+t$ sees endpoint $s$ on line $i$ and endpoint $t$ on line $i+1$, with line numbers modulo three. The trailer starts with END and reports the first five counts. Generate the records from source. A trailer cannot certify the completeness of the enumeration.

| Stage | Count |
| --- | ---: |
| Labeled $H$ satisfying (40) | 483,041 |
| Representatives under relabeling | 10,544 |
| Square-compatible partitions summed over representatives | 10,146,732 |
| Representatives with a cover satisfying (41) | 312 |
| Multisets of six partitions satisfying (41) | 2,696 |
| Multisets admitting a matching | 107 |
| Choices of pairs, oppositions and matchings | 432 |
| Endpoint assignments after the initial Python test | 1,344 |
| Passing all 51-vertex common-neighbour tests | 192 |
| Passing the positive semidefiniteness test | 0 |

Two supports account for the last 107 multisets, contributing 79 and 28 multisets and 328 and 104 matchings. In the first elimination order the first negative principal minor has order 44, 45, 46 or 47 in 44, 32, 92 or 24 cases respectively.

[The first generator](covers.cpp) fills degrees one vertex at a time and stores residual quotas as bit masks. [The second generator](cycles.cpp) builds cycles from the least unused vertex. It precomputes all 15,400 partitions into four triples and subtracts individual pair counts. [The second final check](forms.cpp) assigns the first two complementary pairs to $01/23,02/13$ and tries both orders for $03/12$. Relabeling the four lines always permits this choice. It uses equality in the first inequality of Section 3. Two cells in complementary squares have no common neighbour in $Y$, since the $S$ label of a member of $Y$ cannot avoid both complementary pairs.

## 6. A check with four short integer witnesses

The last 192 candidates fall into exactly four isomorphism classes of size 48. [The short table](witnesses.txt) gives all four representatives and their integer vectors. Write $s=\sum_v w_v^2$ and $b=\sum_{uv\in E(F)}w_u w_v$, with every edge counted once.

| Case | $\operatorname{tr}(A_F^{10})$ | $s$ | $b$ | $4s+2b$ |
| --- | ---: | ---: | ---: | ---: |
| 1 | 2,025,575,766 | 60 | -121 | -2 |
| 2 | 2,025,657,686 | 58 | -117 | -2 |
| 3 | 2,025,576,086 | 74 | -149 | -2 |
| 4 | 2,025,661,526 | 66 | -133 | -2 |

Distinct traces prove that these representatives are pairwise nonisomorphic. For each candidate the code uses the trace to select a representative, constructs a bijection from endpoint permutations, and checks the entire adjacency relation. Each coordinate has absolute value at most two. The four quadratic forms all equal $-2$ and can be checked by summing over edges.

**Numbering in the short table.** Vertices 0 through 11 form $X$ as in Section 5. Each of its three groups of four is a square here. The endpoints on $T$ are 12 through 17, $p$ is 18 and the endpoints on $S$ are 19 through 26, consecutive in pairs. The six squares in $Z$ correspond to $01,02,03,12,13,23$ in order, with vertices 27 through 50. Within each square use the endpoint combinations $00,01,10,11$ in order, with adjacency at Hamming distance one.

After each `case` header, six rows give the three neighbours in $X$ for each cell of the six squares. A and B denote 10 and 11. The next row gives the matchings $01\to23,02\to13,03\to12$. For example `3210` joins cell 0 to cell 3, cell 1 to cell 2 and so on. The last five rows list the 51 coordinates in order.

```sh
python3 -B witnesses.py             # check the four representatives and vectors
python3 -B witnesses.py covers.txt  # also verify all 192 isomorphisms
```
