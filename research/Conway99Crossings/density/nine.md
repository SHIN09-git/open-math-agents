# At most 99 grids in a putative Conway 99 graph

[中文](nine.zh.md) · [Global bound of 96](linebudget.md) · [Global bound of 97](gap.md) · [Global bound of 98](squares.md) · [Basic equations](README.md) · [Eleven grids](eleven.md) · [Red lines](../red_cube.md) · [Counts](nine/all75.txt) · [Enumeration](nine/nine.cpp) · [Independent block checker](nine/finish.cpp) · [Audit](nine/audit.py)

Let a line be a triangle and a grid an induced $3\times3$ rook graph in an $\operatorname{srg}(99,14,1,2)$. Write $g$ for the number of grids and $e_p,d_T$ for the numbers containing a vertex $p$ and a line $T$, respectively. A line is red if $d_T=6$.

**Theorem.** Every vertex $p$ on no red line satisfies $e_p\le9$, even if there are red lines elsewhere. In all cases,

$$
\boxed{g\le99.}
$$

Indeed, a red line gives $g\le86$ by the [cube argument](../red_cube.md). Otherwise $9g=\sum_p e_p\le99\cdot9$. Equality requires exactly nine grids through every vertex. The proof makes no assumption of graph symmetry and does not rely on an external computation excluding red lines.

By the [point bound](README.md) and its [equality case](eleven.md) we need only exclude $e_p=10$ at a vertex on no red line. The [earlier local test](ten.md) needed just five complements for its theorem about a line on no grid. Here we handle all 75.

For just the [last four tables](nine/four58.txt), see section 4 or use the [standalone endpoint test](nine/endpoints.py) with these four records. Full counts and commands for a fresh enumeration are in section 5.

## 1. Integer tables

Write $T_0,\ldots,T_6$ for the seven lines on $p$. Call their fourteen vertices other than $p$ endpoints. Choose one endpoint on each of $T_i,T_j$. Their common neighbour other than $p$ is a corner. Each pair of labels $e=ij$ gives a group $X_e$ of four corners. The 21 groups partition the 84 non-neighbours of $p$. Each corner sees two endpoints and twelve corners.

Join two of the seven lines when they share a grid, giving the point graph $D_p$. It has ten edges, and the degree of $T$ is $d_T$. Its complement $F$ has eleven edges. The absence of a red line through $p$ excludes isolated vertices of $F$, the equations below exclude degree one and the [four-line theorem](../clique/README.md) excludes an independent four-set. There are 203,385 labelled choices. Order the labels by nondecreasing degree, then minimize the edge list lexicographically within the degree classes. This gives 75 representatives.

Let $A$ be the adjacency matrix of the 99-vertex graph, $J$ the all-ones matrix and $h_e$ the indicator of $T_i\cup T_j\cup X_e$. Set

$$
P=3I-A+J/9,\qquad v_e=Ph_e.
$$

Since $A^2+A=12I+2J$, we have $P^2=7P$ and $AP=-4P$. Each $v_e$ vanishes at $p$ and the endpoints. For $e\notin F$ the nine vertices form a grid and $v_e=0$. Let $R$ consist of the columns $v_f$ restricted to the corners, with zero columns outside $F$. Write $m_{xf}=|N(x)\cap X_f|$. For $x\in X_e$,

$$
R_x(f)=
\begin{cases}
2-m_{xf} & f=e,\\
1-|e\cap f|-m_{xf} & f\ne e.
\end{cases}
\qquad \sum_{f\ni i}R_x(f)=0. \tag{1}
$$

The last equation follows from $\sum_{j\ne i}h_{ij}=(A+4I)\mathbf1_{T_i}$. For $e\in F$, the sorted values of $R_x(e)$ in its own group must be $2222,1122,1111,0112$ by [Section 2 of the point bound](README.md). Thus each such column is nonzero, excluding degree one in $F$.

Take a sorted multiset of four permissible rows for each group, writing $R_e$ for the resulting four rows. From $P^2=7P$,

$$
\Gamma_{ef}=\sum_{x\in X_e}R_x(f)
=h_e^\top v_f=\frac{v_e^\top v_f}{7},\qquad
\Gamma=\Gamma^\top,\qquad
\sum_e R_e^\top R_e=7\Gamma. \tag{2}
$$

First enumerate symmetric first moments $\Gamma$ obtainable as group sums. For each, enumerate tables of 21 multisets satisfying the outer-product condition. Sorting only names the four corners. It leaves their endpoint assignments open.

## 2. Necessary conditions for adjacency

**Endpoints.** Each line $T_i$ splits each of the six groups $X_{ij}$ into two pairs according to which endpoint the corners see. By $Av_f=-4v_f$, the twelve corners seen by one endpoint have row sum zero. Equivalently, give one pair in each group a plus sign and the other a minus sign. The sum of the six differences must vanish, since $\sum_{j\ne i}\Gamma_{ij,f}=0$ by (1) and (2).

There are three unordered splits of each group into pairs. In type $0112$ the centre and isolated corner are opposite in the square, since a diagonal edge cannot coexist with a row or column edge. So the entries 0 and 2 cannot be paired. For each line retain the splits occurring in some zero sum. In $X_{ij}$ the two lines need different splits to realize all four endpoint combinations. We only test whether distinct choices are available.

**Corners.** The adjacency block $B_{eh}$ from $X_e$ to $X_h$ has row sums specified by (1), and column sums from the reverse direction. We have $B_{he}=B_{eh}^\top$ and symmetric diagonal blocks with zero diagonal. The eigenvector equations at the corners give

$$
\sum_h B_{eh}R_h=-4R_e. \tag{3}
$$

First allow each corner to choose its neighbours independently. When choosing $k$ corners in another group, exclude those with reverse demand zero and include all with reverse demand four. Within the same group exclude the vertex itself. Reject a table if the required neighbour sum is impossible. Then list all binary $4\times4$ matrices with the specified margins for each unordered group pair. For one corner take the set of contributions from each block. Pick one from each set to sum to its target. Delete any matrix whose contribution has no such completion, also deleting the transpose choice. Revisit affected rows.

**Common neighbours.** For distinct $x\in X_e,y\in X_h$ let $s(x,y)$ count their shared endpoints. Strong regularity gives

$$
\sum_f (B_{ef} B_{hf}^\top)_{xy}+(B_{eh})_{xy}=2-s(x,y). \tag{4}
$$

Fix $x$ and vary $y$ over one group. For disjoint $e,h$ the target is $(2,2,2,2)$. If they share one label, two of the corners see the same endpoint as $x$, giving a permutation of $(1,1,2,2)$. If $e=h$, omit $y=x$ and use any permutation of $(1,1,2)$.

For each $f$ take the dot products of row $x$ of $B_{ef}$ with all four rows of $B_{hf}$. For $f=e$ set position $x$ of the row to 1 first, adding exactly the direct edge in (4). For $e=h$ use the same matrix on both sides and set the omitted coordinate to zero. Allow different occurrences of one block in separate summands to make independent choices. This relaxes the test.

Add one vector per summand. Partial sums are nonnegative, so discard any with an entry exceeding two. Work back from the targets to retain row choices and matrices occurring in some solution. Alternate (3) and (4) to a contradiction or a fixed point. If needed, choose a block and force each remaining matrix in turn, repeating the reductions. One block with every choice refuted suffices. Any actual graph supplies a completion in every test and at least one surviving branch.

## 3. Exhaustive traversal

1. [First moments](layers.hpp). The C++ enumeration solves (1) column by column and imposes symmetry on the group sums. For fixed $F$, take the lexicographically least upper triangle of $\Gamma$ under $\operatorname{Aut}(F)$ and weight it by the orbit size. A [Python enumeration](nine/first.py) reconstructs all matrices from four free columns by rational elimination and checks every representative and weight. Only the seven local labels are permuted.
2. [Outer products](nine/moments.hpp). Use the 66 upper triangular entries on eleven columns and the sums of squares of the sums and differences of each column pair, giving 176 quantities. Reject a choice if the residual lies outside the sums of the other groups' minima and maxima in any coordinate. Process groups in increasing order of remaining domain size. Solve identical residual problems at one level only once, giving a directed acyclic graph with one table per source-to-terminal path.
3. [State keys](nine/data.hpp). For each $F$ the seven linear equations have a minor of order seven nonzero modulo three, hence nonzero over the rationals. Write a full row as $uC$ in terms of its free coordinates $u$. The selected outer products sum to $C^\top(\sum u^\top u)C$, so the ten upper triangular entries on the free columns determine the residual at a given level. Keys are compared in full. The terminal test uses all 176 entries. Path counts use unsigned 64-bit integers with overflow checks.
4. [Scalar bounds](nine/bounds.hpp). Move $4R_e$ to the left of (3). Take both signs of each coordinate and of each sum and difference of two coordinates, giving 242 directions. Maximize each contribution independently. A negative sum of maxima is impossible. Iterate this test with the outer-product intervals before building the path graph. For large graphs, 128 pilot paths suggest up to 64 such necessary inequalities. Compute the maximum possible suffix score backwards for each inequality. Discard a branch only when the prefix plus that maximum is negative. If the specified row is absent give its own group 128 credit, enough to cover at most $12\cdot8$ loss elsewhere. Sampling only chooses inequalities.
5. [Endpoints](nine/balance.hpp), [single corners](nine/sums.hpp) and [blocks](nine/adjacency.hpp). Check a line as soon as its six groups are known. For sums, split the terms in two and match complementary partial sums. Encode the four free columns in base 256 in an unsigned 32-bit word. A difference has each coefficient bounded in absolute value by $16\cdot4=64$, or $24\cdot4=96$ for endpoints. Equality modulo $256^4$ therefore forces each difference to vanish, starting with the lowest digit. Hash lookups still compare the actual values.
6. **Independent replay.** The enumerator outputs every block survivor as `B` before using [common neighbours](nine/common.hpp). It labels subsequent survivors `OPEN` after a preliminary test branching on at most twelve blocks. The [second C++ program](nine/finish.cpp) includes no enumerator headers. It reconstructs the matrices for each `B` table row by row from the margins, tests a base-48 integer linear projection of (3) by sorting and matching, and uses 81-bit sets for the sums in (4). It can try every nonsingleton block for branching. The projection need only be a necessary test. This replay includes tables with no `OPEN` label.

## 4. Why the last four tables fail

Graph 58 has edges `02 04 13 15 25 26 34 36 45 46 56`. It gives 2,768,987 `B` records, of which 1,041 carry the additional `OPEN` label. Testing each block separately and restoring all domains between blocks leaves [four tables](nine/four58.txt), each of weight one. They have the same $\Gamma$. Permute the group and column labels by $(0\ 1)(2\ 3)(4\ 5)$ and sort the rows again within each group. This exchanges tables 1 and 2, and tables 3 and 4. The permutation acts only on the descriptions of the candidates.

**Retaining exclusions.** Each block has a domain of possible matrices. First apply (3) and (4) until no domain shrinks. Choose a block $U$. Starting each time from these same domains, fix $U$ to one of its possible matrices $M$ and repeat the reductions. If any domain becomes empty, $M$ is impossible.

Restore the original domains and **delete only the refuted values of $U$**. Reduce again, then test the second block $V$. In any realization the actual matrix of $U$ would have survived the first test and all other actual matrices would still be available on restoration. The actual matrix of $V$ would therefore pass the second test. No intersection of restrictions from distinct surviving branches is taken.

**Reading the table.** `02-16` means $B_{02,16}$. Encode a matrix by four hexadecimal digits in row order, with digit $i$ equal to $\sum_{j=0}^3 2^j B_{ij}$. Rows and columns start at zero, with corners in input order. For example, each row of `1241` has a single 1, in columns $0,1,2,0$ respectively. The domain sizes are taken after reduction at the corresponding stage.

| Input row | First block $U$ | Trials | Surviving matrices of $U$ | Second block $V$ | All matrices tested at $V$ | Left |
| ---: | --- | ---: | --- | --- | --- | ---: |
| 1 | `02-16` | 10 | `1241 1421` | `16-16` | `6996 a5a5 cc33` | 0 |
| 2 | `06-13` | 10 | `3480 3840` | `06-06` | `6996 a5a5 cc33` | 0 |
| 3 | `36-45` | 6 | `2804` | `26-45` | `1082 2081 8012 8021` | 0 |
| 4 | `26-45` | 6 | `8012` | `36-45` | `2408 2804 4802 8402` | 0 |

For table 1, $B_{02,16}$ has row sums $(1,1,1,1)$ and column sums $(2,1,1,0)$. Its margins give $4!/2!=12$ choices. The initial reductions leave ten. Two survive the individual trials. Since $X_{16}$ lies in a grid, $B_{16,16}$ is a four-cycle, with three possible labellings. All three now give contradictions. In table 3, the margins of $B_{36,45}$ are $(1,1,0,1)$ and $(0,1,1,1)$, giving $3!=6$ matchings. Only `2804` survives. Every remaining choice for $B_{26,45}$ then fails.

The [Python replay](nine/four.py) constructs domains from the input, uses integer tuples for (3) and (4) and compares its results with the table above. Only the two block names guide the tests. The counts and matrix codes are checked afterwards. There are $2(10+3)+2(6+4)=46$ trials, or just 23 using tables 1 and 3 up to relabelling. The [C++20 checker](nine/finish.cpp) uses no such schedule. It first tests blocks separately. For any surviving table it makes another pass in order of increasing initial domain size, retaining exclusions. Both implementations refuted all four tables.

Run the following in `density/nine` to check just this step. The `--separate` option reproduces the earlier test and should exit 1 with four survivors. The default test should exit 0 with `B checked 4 weighted 4 left 0`.

```bash
python3 -B four.py
g++ -std=c++20 -O3 finish.cpp -o finish
./finish --separate < four58.txt || test "$?" -eq 1 || exit 2
./finish < four58.txt
```

**A second proof.** [Two endpoint differences](nine/endpoints.md) give vectors $y_4,y_5$ with $By_i=0$. These row sums together with (3) exclude the four tables without using (4). Tables 3 and 4 force identical partitions on $X_{45}$, and tables 1 and 2 leave 60 pairs of sign assignments each for a joint test. Run `python3 -B endpoints.py` with only `four58.txt` alongside it.

## 5. Counts and reproduction

The [per-graph ledger](nine/all75.txt) uses indices 0 through 74 in enumeration order. Each representative of $F$ contributes once.

| Stage | Count |
| --- | ---: |
| First moments | 69,509 |
| First-moment orbit representatives | 42,247 |
| First moments with a path | 23,071 |
| Paths after outer products and preliminary scalar bounds | 1,595,387,493,122 |
| Passing endpoints and individual corners | 1,025,275,334 |
| Passing block equations | 4,653,187 |
| Open after preliminary common-neighbour tests | 3,465 |
| Unrefuted by the independent checker | **0** |

Except for the representative count, these figures include the first-moment orbit weights. The first seven rows correspond to `first reps live paths single blocks opened` in `all75.txt`. The additional columns `rows` and `rare` count the actual `B` and `OPEN` records without weights, 3,146,772 and 3,154 respectively. The independent checker started with all 3,146,772 tables and refuted every one. This excludes ten grids at a vertex on no red line.

**How these counts were checked.** The run was split across graphs and, for graph 58, across intervals of first-moment indices. Three large first moments of that graph (zero-based indices 1902, 1929 and 2017) also used intervals of path ranks. At a state with incoming rank $r$, give its outgoing arcs consecutive half-open intervals of lengths equal to their child path counts, starting at $r$. Assign intervals before testing either the scalar cuts or the endpoint conditions. Skipping a subtree outside an interval thus has no effect on the other path ranks. The individual-corner count for each of the three first moments was checked by traversing its entire rank range through that test. Traces were joined in traversal order with any overlaps compared byte for byte and included just once. The audit took logs for all 75 graphs in one run, regenerated first-moment orbits, checked all output tables and compared the resulting ledger with the earlier counts and hashes byte for byte. The commands below reproduce the same ledger without splitting inside a first moment.

Run in [`density/nine`](nine/) with a C++20 compiler and Python 3.10 or later. Only standard libraries are needed. Allow substantial computing time and several GB of free disk space for a full run. In Bash,

```bash
g++ -std=c++20 -O3 -march=native nine.cpp -o nine
g++ -std=c++20 -O3 -march=native finish.cpp -o finish
./nine --grams --blocks > all.log || test "$?" -eq 1 || exit 2
python3 -B audit.py --finish ./finish --jobs 4 --sample 1 all.log > ledger.txt &&
    diff -u all75.txt ledger.txt
```

* To rerun graph 58 alone, use `./nine --grams --blocks 58 > 58.log` followed by `./finish --open --separate < 58.log`. Expect exit 1 twice. Replacing the `LEFT` labels by `B` on the four output records gives `four58.txt` up to order. The [previous subset ledger](nine/counts.txt) covers the other 74 graphs.
* For a small test, run `./nine --grams --blocks 2 > small.log` followed by `python3 -B audit.py --finish ./finish --subset --sample 1 small.log`. Subsets still require all parts of every included graph.
* Run the graphs individually or give one graph `--part=i/n` in separate runs with distinct output files. This selects zero-based representative indices modulo $n$. Supply exactly the parts 0 through $n-1$ for that graph. Pass all files to [`audit.py`](nine/audit.py) in any order. Keep the default orbit reduction and scalar bounds for the full audit.
* Exit 1 from `nine` indicates `OPEN` records, exit 2 an error. On standard input `finish` checks all `B` records by default, or just `OPEN` with `--open`. It returns 1 for unrefuted tables and 2 on input errors or an empty selection. The audit sends all `B` records to `finish` in batches and checks the number and total weight replayed. It also uses [`replay.py`](nine/replay.py) for up to `--sample` extra checks per graph.
* A `B` line gives the eleven edges of $F$, the weight and the $84\times11$ digits $R_x(f)+4$ in row-major order. A `G` line closes one first moment with $F$, its upper triangle (value $v$ encoded by adding $8+v$ to the code of `a`), its weight and four weighted counts. An `F` line closes one graph or part.
* For each `G`, hash the fields starting with the upper triangle, joined by single spaces and ending with LF, followed by the byte-sorted raw SHA-256 digests of its `B` digit strings. Hash the concatenated raw digests in upper-triangle key order. All hashes are SHA-256. This makes comparisons independent of partition order. The audit regenerates first moments and tests the output tables. Checking the traversal of omitted branches still requires the enumerator.
