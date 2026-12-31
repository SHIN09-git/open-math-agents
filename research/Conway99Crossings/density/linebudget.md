# At most 96 grids in a Conway 99-graph

[中文](linebudget.zh.md) · [Nine-page Chinese PDF](../output/pdf/conway-grid96-zh.pdf) · [Reproduction files](linebudget/) · [The bound 97](gap.md) · [Square matchings](squares.md)

**Theorem.** If an $\operatorname{srg}(99,14,1,2)$ exists, its number $g$ of induced $3\times3$ rook graphs satisfies

$$
\boxed{g\le96.}
$$

Call triangles lines and induced rook graphs grids. We assign an integer score to each point. The total score is nonnegative, but if there were at least 97 grids the upper bounds on the individual scores would sum to at most $-12285$.

Two refinements to the [bound 97](gap.md) matter here. First, seven forbidden seven-edge patterns also rule out 26 additional eight-edge patterns. Second, at a point on nine grids we keep track of how the matchings preserve mate pairs. Just 142 combinations of first moments and preservation counts need a further test using second moments and the individual adjacency equations.

## 1. The target scores

Let $e_p,d_T$ count grids through a point $p$ and containing a line $T$, respectively. A red line ($d_T=6$) gives the [stronger bound 86](../red_cube.md). Suppose no line is red. By the [point bound](nine.md) and the [grid projection property](../clique/README.md), writing $A$ for the adjacency matrix, we have

$$
f_p=9-e_p\ge0,\qquad t=99-g,\qquad
\sum_p f_p=9t,\qquad Af=3f+t\mathbf1.
\tag{1}
$$

Indeed, sum $Ax=3x+\mathbf1$ over all grid indicator vectors $x$.

Suppose $g\ge97$, so $0\le t\le2$. If $f_p\ge3$, then $3f_q+t\ge f_p$ at each neighbour $q$. All fourteen neighbours have positive $f_q$, so $f_p\le4$ by the total of at most 18. The value three would give $(Af)_p\le11<14$. We need only the following four rows.

| $e_p$ | $f_p$ | Upper bound on $S_p$ |
| ---: | ---: | ---: |
| 9 | 0 | $-59700$ |
| 8 | 1 | $265644$ |
| 7 | 2 | $595635$ |
| 5 | 4 | $666744$ |

In each row

$$
2S_p\le -119400+655335 f_p.
\tag{2}
$$

Once the table and $\sum_p S_p\ge 0$ are established, we have the contradiction

$$
0\le 2\sum_p S_p\le-119400\cdot99+655335\cdot18=-24570.
$$

The proof does not require a prior assumption $g\le97$.

## 2. Scoring a mate pair

Label the seven lines at $p$ by $T_0,\ldots,T_6$. Two labels are adjacent in $D_p$ if their lines share a grid. The degree $d_i$ of label $i$ equals $d_{T_i}$. Mark one degree-zero label if there is one. Write $o_j$ for its indicator at $j$ and $M_p$ for the presence of a mark at $p$. Let

$$
m_p=\binom{e_p}2-\sum_i\binom{d_i}2.
$$

This counts unordered pairs of disjoint edges of $D_p$, hence crossings of two grids meeting only at $p$.

Use the [crossing selection and bridge bound](squares.md). Choose one direction per crossing, obtaining two pairs of lines each joined by exactly two bridges. Let $c(T,U)$ count selections of the pair $T,U$. For a directed edge $py$ let $T_i$ be its line, called the base. The twelve off-line neighbours of each base point form a fibre of six mate pairs. The edges between two fibres form a perfect matching. After removing the mate pairs used by grids containing the base, the remaining labels on the $p$ side are

$$
J_i=\{j\ne i:ij\notin E(D_p)\}.
$$

Pull the remaining mate pairs on the $y$ side back through the matching. This pairs up two copies of each label in $J_i$. Consider a pair $j,k$ corresponding to the line $U$ at $y$. Its mark $o_U$ is read at $y$. If $j=k$ the pair is preserved and $h=0$. Otherwise set

$$
h=c(T_j,U)+c(T_k,U),\qquad
r_j=\min(2,d_j-[jk\in E(D_p)]),
$$

with $r_k$ defined similarly. The bridge bound gives $c(T_j,U)\le \min(r_j,d_U)$ and likewise for $k$. Over all directed edges and pairs, $\sum h=8\sum_p m_p$ since each crossing selects two line pairs, each counted on two bridges in both directions.

Take the following [rates](linebudget/rates.txt) according to the base degree $d=d_i$. The three values of $B$ refer to a marked line, a degree-one line, and any other degree-zero line. Set $B=0$ for degree at least two.

| $d$ | $u$ | $\mu$ | $B_*$ | $B_1$ | $B_0$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 6000 | 3000 | 6000 |
| 1 | 3000 | 6000 | 6000 | 3000 | 4500 |
| 2 | 3671 | 7342 | 7835 | 2534 | 6000 |
| 3 | 6000 | 12000 | 9000 | 3000 | 6000 |
| 4 | 1733 | 0 | 6866 | 3000 | $-2614$ |

Start with $6000h$. Add $\mu(o_U-o_j)$ for a preserved pair and $2B(U)-B(T_j)-B(T_k)$ for a split pair. These changes sum to zero. Reversing a bridge interchanges the two preserved pairs. A split mate pair contributes $2B$ once and $-B$ on each of two pairs in reverse.

Next subtract $u\,o_U(o_j+o_k)$. Let $x$ count matching edges joining marked mate pairs among the three fibres of this base, counting each edge once. The subtraction over both directions totals $2ux$. Section 3 pays this back.

With $z=o_j+o_k$, maximize over the four possible classes of $U$. The adjusted contribution is at most

$$
\begin{aligned}
 w_i(j,j)&=
 \begin{cases}
 \max(-\mu,-2u)&o_j=1,\\
 \max(0,\mu)&o_j=0,
 \end{cases}\\
 w_i(j,k)&=\max\{2B_*-uz,\ 2B_0,\\
 &\qquad 2B_1+6000(\min(1,r_j)+\min(1,r_k)),\
 6000(r_j+r_k)\}\\
 &\qquad - B(T_j)-B(T_k)\qquad(j\ne k).
\end{aligned}\tag{3}
$$

## 3. Three charges per line

For a non-edge $ij$, the four choices of one endpoint other than $p$ on each of $T_i,T_j$ give four common neighbours other than $p$. These are the corners $X_{ij}$, in a two-by-two array. Let $s_{ij}$ count internal edges retaining the $i$ endpoint, equivalently the number of preservations of pair $j$ in the two matchings out of $p$ on base $i$. Write $\delta_{ij}$ for the number of diagonal edges and $L_{ij}$ for the total number of internal edges. The [corner restriction](README.md) gives

$$
L_{ij}=s_{ij}+s_{ji}+\delta_{ij}\le2,\qquad
(s_{ij}+s_{ji})\delta_{ij}=0.
\tag{4}
$$

Define $F_{ij}=100s_{ij}+10s_{ji}+\delta_{ij}$. For $d_i\ge2$ put

$$
q_i=1000\sum_{j\in J_i}F_{ij}+
\begin{cases}F_{io}&\text{if label }o\in J_i\text{ is marked},\\999&\text{if there is no mark}.\end{cases}
$$

A positive-degree base leaves any marked pair in the fibre. Each of the three sums is at most eight, so the digits do not carry.

Use a charge $\lambda_i=0$ for degree zero and $8uM_p/3$ for degree one. For degree one the three charges sum to at least $2ux$ by [equation (2) in the preceding proof](gap.md). For higher degrees look up $(d_i,q_i)$ in the [fee table](linebudget/fees.txt). Each row gives the degree, record and charge. We require for every base $I$ that

$$
\sum_{p\in I}\lambda_I(p)\ge2ux.
\tag{5}
$$

**Finite check.** Each of the three fibres has $2r$ remaining points, $r=6-d$. Number the mate pairs in fibre $A$ as $(0,1),(2,3),\ldots$. Transport these numbers by the matchings $AB,AC$. Enumerate the mate involutions on $B,C$ and a permutation $\pi$ from $B$ to $C$. One full turn in the cyclic order $A,B,C,A$ acts by $\pi$ from any fibre. For each pair the number of its two images that are mates is $s_{ij}$. The numbers of its points fixed by $\pi$ and sent to their mate are $s_{ji}$ and $\delta_{ij}$, respectively, as shown in [the three-fibre argument](gap.md). Check (4) for every pair. In each fibre allow any pair or no pair to be marked. Test (5) in all $(r+1)^3$ assignments.

| $d$ | Trials before (4) | Passing (4) | With mark assignments | Distinct records | Minimum slack in (5) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 120 | 54 | 1,458 | 22 | 2 |
| 3 | 11,520 | 5,472 | 350,208 | 182 | 2 |
| 2 | 3,467,520 | 2,107,320 | 263,415,000 | 579 | 1 |

The [program](linebudget/fibres.cpp) reduces the two mate involutions by simultaneous relabellings preserving the pairs of $A$. This merely conjugates $\pi$, which still ranges over all permutations. It checks orbit coverage, table coverage and the inequalities. Linear programming helped find the rates. Verification uses the fixed integers alone.

Let $P_{iy}$ be the pairing read along $py$. Set

$$
S_p=-48000m_p+\sum_i\left(\lambda_i+
\sum_{y\in T_i\setminus\{p\}}\sum_{jk\in P_{iy}}w_i(j,k)\right).
$$

The total of $h$, (3) and (5) give $\sum_p S_p\ge0$.

## 4. Five, seven or eight edges

**Forbidden subgraphs.** The [square search](squares.md) only requires the listed edges to give grids. An unlisted pair can still give a grid. Thus an exclusion on seven edges eliminates every eight-edge graph containing that pattern.

The [inputs](linebudget/cases.txt) are seven seven-edge and nineteen eight-edge graphs. Read two digits per edge and add the squares in that order. The `--branch` option repeats the earlier final branching step. Let $Y$ be the vertices already placed. Each remaining corner $x$ has a domain of possible sets $N(x)\cap Y$. Reduce these domains using outstanding common-neighbour counts on pairs in $Y$, apply the [single-corner quadratic form test](squares.md), then reduce again. Choose a smallest domain of size greater than one. Fix each of its choices in turn, reduce by the same common-neighbour counts, and recurse. Reject only when every branch fails. A state with only singleton domains is reported as unresolved.

Every last entry of the [26 transcripts](linebudget/square-counts.txt) is zero. For example `4536120502562325` gives $65415672,10702710,9774337,1328,0$. Recursion eliminates all 1,328 branches. Floating point proposes vectors, but a quadratic rejection needs a strictly negative integer value. The `--audit` option also checks the original graph coordinates.

**Upper bounds at a base.** For each direction enumerate the pairings of two copies of every label in $J_i$. Keep the largest sum of (3) for each loop count and number of loops on the mark. Combine two directions independently. Their totals are $\sum_j s_{ij}$ and $s_{io}$ when a mark exists. Take the largest charge for these counts and mark status in the [table](linebudget/fees.txt), using the direct rule in degrees zero and one. Maximize independently on each base, sum and subtract $48000m_p$. The choice of a mark among several isolates is immaterial since they are interchangeable.

The [census](linebudget/points.py) takes all seven-vertex graphs of maximum degree at most four with no four-clique. Apply the direct exclusions first, then the seven-edge subgraph test, then the [degree-four restriction](../double_hits.md).

| Edges | Labelled | Orbits | Direct | Additional subgraphs | Degree-four test | Scored | Largest bound |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 20,307 | 20 | 0 | 0 | 0 | 20 | 666744 |
| 7 | 111,240 | 57 | 7 | 0 | 0 | 50 | 595635 |
| 8 | 180,390 | 77 | 19 | 26 | 1 | 31 | 265644 |

The relaxed optima need not be realizable.

## 5. Nine edges

By the [local square result](squares.md) only ten graphs remain, with one isolate each, labelled 6. We now couple the seven bases through a common set of first moments and then test the high scores using the adjacency equations.

**First moments and loops.** Write $F$ for the twelve non-edges. For $e=ij\in F$, let $h_e$ be the indicator of $T_i\cup T_j\cup X_{ij}$. Put $P=3I-A+J/9$ with $J$ the all-ones matrix, and $v_e=Ph_e$. Use the [corner identities](README.md)

$$
\Gamma_{ef}=h_e^\top v_f=\tfrac17v_e^\top v_f,\qquad
\sum_{f\ni i}\Gamma_{ef}=0.
$$

We have $\Gamma_{ee}=8-2L_{ij}\in\{4,6,8\}$. For distinct non-edges sharing a label, $\Gamma_{ef}=-E(X_e,X_f)\in[-8,0]$. For disjoint labels, $\Gamma_{ef}=4-E(X_e,X_f)\in[-12,4]$, where $E$ counts edges between groups. Enumerate symmetric integer matrices as in [the preceding proof](gap.md).

Combine both directions at base $i$ into a four-regular multigraph on $J_i$. There are $s_{ij}\le L_{ij}$ loops at $j$. The multiplicity between distinct labels $j,k$ is at most $-\Gamma_{ij,ik}$, since each pair uses a distinct edge between the two corner groups. Keep the best weight for each loop vector. Across bases require $s_{ij}+s_{ji}\in\{0,L_{ij}\}$, which determines $\delta_{ij}$ and all records $q_i$. Discard records absent from the exhaustive enumeration in Section 3. Add the charges for the others.

[Python](linebudget/nine.py) builds the two directional pairings separately. [C++](linebudget/nine.cpp) enumerates four-regular multigraphs directly. The matrix generators are also different. Both bound a loop vector by an upper allowance for its charge. Stop a branch if the current score plus the best remaining allowances and weights cannot exceed $-59700$.

| Edges | Matrices | Combinations above $-59700$ |
| --- | ---: | ---: |
| `010203041213142535` | 2,734 | 4 |
| `010203041213152425` | 19,807 | 51 |
| `010203041213152434` | 5,112 | 0 |
| `010203041213152435` | 24,254 | 0 |
| `010203041213152445` | 6,796 | 9 |
| `010203041213243545` | 15,693 | 21 |
| `010203041213253545` | 1,234 | 0 |
| `010203041215253435` | 11,109 | 0 |
| `010203121425343545` | 20,013 | 57 |
| `010203141524253435` | 15,607 | 0 |
| **Total** | **122,359** | **142** |

Both computations give the same [high scores](linebudget/high.txt) entry by entry. Each row gives the graph, score, 24-digit loop word and 78 entries of the upper triangle, in lexicographic non-edge order. For $i<j$ the two digits are $s_{ij},s_{ji}$.

**Second moments and individual vertices.** In all 21 groups put $R_x=(v_f(x))_{f\in F}$. For $x\in X_e$,

$$
R_x(f)=
\begin{cases}
2-|N(x)\cap X_e| & f=e,\\
1-|e\cap f|-|N(x)\cap X_f| & f\ne e.
\end{cases}
$$

Each row satisfies seven zero-sum equations. The four rows of a group sum to the corresponding row of $\Gamma$, or to zero for a grid. Enumerate multisets of four rows as in the [corner-table construction](README.md). Impose one more condition. A non-grid group has an internal degree-two vertex exactly when $s_{ij}=s_{ji}=1$, in which case there is one. Indeed, two incident internal edges must be a row edge and a column edge. This fixes the number of zeros in the group's own column.

The identities $P^2=7P$ and $AP=-4P$ give

$$
\sum_x R_x^\top R_x=7\Gamma,\qquad
\sum_{y\sim x}R_y=-4R_x.
\tag{6}
$$

The centre and fourteen endpoints have zero rows. The [verifier](linebudget/moments.cpp) tests the first equality through the squared lengths of the twelve columns and their pairwise sums and differences. These 144 quantities determine the symmetric matrix. Take lower and upper bounds for each quantity over each group. Delete a choice if it cannot attain the target even with the bounds for the other groups. Where necessary branch exhaustively on a smallest undecided group.

For each complete table use the [individual vertex test](blocks.hpp) on the second equation. For a fixed $x$, the numbers of neighbours needed in each group are specified by $R_x$, taking the missing coordinates of grid groups as zero. Choose those neighbours, excluding $x$ and vertices whose reverse demands forbid adjacency. Even allowing incompatible choices for different $x$, the required twelve coordinates of $-4R_x$ must be attainable simultaneously.

| Graph | High scores | With complete tables | Tables | Passing the vertex test |
| --- | ---: | ---: | ---: | ---: |
| `010203041213142535` | 4 | 4 | 18,792 | 0 |
| `010203041213152425` | 51 | 0 | 0 | 0 |
| `010203041213152445` | 9 | 3 | 6,066 | 0 |
| `010203041213243545` | 21 | 0 | 0 | 0 |
| `010203121425343545` | 57 | 0 | 0 | 0 |
| **Total** | **142** | **7** | **24,858** | **0** |

Tables are counted separately for each high score. Thus $S_p\le-59700$ at all nine-grid points. Section 1 now gives $g\le96$. $\square$

## 6. Reproduction

For prerequisites see the [point bound](nine.md), [four-line theorem](../clique/README.md), [square search](squares.md) and [red-line bound](../red_cube.md). In [`density/linebudget`](linebudget/) run [`bash run.sh`](linebudget/run.sh) with Python 3.10+ and a C++20 compiler. No third-party mathematical libraries are required. The script reruns all 26 square searches, verifies the integer tables, and generates the high cases twice for a direct comparison. `bash run.sh quick` uses the saved square transcript but recomputes the other parts.

The [rates](linebudget/rates.txt) and [fees](linebudget/fees.txt) are fixed inputs. Section 3 verifies the certificate independently of its discovery. The [square counts](linebudget/square-counts.txt) use the audit and projection options. Platforms can propose different vectors with floating point, so intermediate counts can vary. A valid run must finish with every branch excluded. A timeout or an open branch is inconclusive.
