# A line-by-line excess bound

For a putative $\operatorname{srg}(99,14,1,2)$ we prove

$$
D>20g-1866,\qquad n>g+1146,\qquad n\ge1242.
$$

Here $n$ counts unordered pairs of disjoint triangles with exactly two edges between them, $g$ counts induced $3\times3$ rook grids and $D=2(n-2079+9g)$. We use the notation and the geometric facts in [sections 1–3 of the crossing argument](README.md), including (1), (2), (4) and the bounds by tip. This proof is independent of the earlier numerical certificates. It uses one observation from [the analysis of zero excess](zero.md), proved below in the needed local form.

Run `python -B excess.py` in this directory with Python 3.10 or later. The [verifier](excess.py) uses the standard library, [cell weights](excess_cells.txt), [tip weights](excess_tips.txt) and the graph and table routines in [verify.py](verify.py) and [zero.py](zero.py). See also the [Chinese version](excess.zh.md).

## 1. Where the excess occurs

For a nonedge $T,V$ at $p$, set $\epsilon_{TV}=\delta_T+\delta_V-2\ge0$. Write $D_p^*$ for the sum over nonedges at $p$, reserving $D_p$ for the seven-vertex graph. For a line $T$ write $E_T$ for the sum of $\epsilon_{TV}$ over all three points of $T$ and all nonneighbors $V$ of $T$ there. Then

$$
D_p^*=\sum_{T\ni p}a_T-2(21-e_p),\quad \sum_p D_p^*=D,\quad
\sum_T E_T=2D,\quad \sum_p\sum_{T\ni p}E_T=6D. \tag{10}
$$

Fix $T$. Suppress the $d_T$ grid pairs in each of its three fibers. Each remaining fiber has $r=6-d_T$ mate pairs with $a=a_T$ inactive and $h=2r-a$ active vertices. Classify the pairs by their number of inactive members, writing $b_i,m_i,z_i$ for the counts with two, one and zero in fiber $i$.

Whenever a matching between fibers takes a mate pair to a mate pair, call this a **link**. The reverse-deficit rule of §1 in the crossing argument says that a pair with $\delta_T$ inactive members has exactly $2-\delta_V=\delta_T-\epsilon_{TV}$ links. A link joins pairs of the same class. With $f$ links in total we obtain

$$
E_T=3a-2f. \tag{11}
$$

In particular $E_T$ and $a$ have the same parity.

**When $E_T=0$.** All pairs of two inactive members have both links. Hence their counts in the three fibers agree, say $b_i=b$. We cannot have $b=1$ because the three unique pairs would give another grid or $K_{3,3}$. It follows that $m_i=m=a-2b$ and $z_i=z=r-b-m$ are constant. The $3m$ mixed pairs (one inactive member) have one link each, so $m$ is even. If $m>0$ then $z>0$. Otherwise, in any remaining active triangle the three vertices all have inactive mates, and their three mixed pairs would have to be paired among themselves. When $m=0$, $z=1$ would give another grid using the two active triangles. Thus $h=m+2z$ cannot equal two.

**When $E_T=1$.** The number of missing links at pairs with two inactive members is even, counting missing incidences, since it is $2\sum b_i$ minus twice the number of links of that class. So these pairs have both links, again giving common $b,m,z$. Now $m$ is odd. It cannot be one. The matches between the double-inactive pairs use up that entire class, so a single remaining inactive vertex per fiber would give an active triangle. Therefore $m\ge3$. Each of the $h$ active triangles accounts for at most one link between mixed pairs, as such a link uses two vertices of the triangle and each mixed pair has at most one link. Hence $E_T\ge3m-2h$, which excludes $h=1,3$.

Define a line charge $C_T$ as follows.

| $h$ | $1,3$ | $2$ | odd $h\ge5$ | other |
| --- | ---: | ---: | ---: | ---: |
| $C_T$ | 3 | 2 | 1 | 0 |

We have proved $E_T\ge C_T$. If $C_T=0$, either $E_T=0$ or $E_T\ge2$.

## 2. Two tests at one point

Call $T$ **small** when $a_T=2$ and $d_T\le3$. In particular $C_T=0$. The tests below give either a lower bound on unused excess $\sum_{T\ni p}(E_T-C_T)$ or a pair that cannot occur among the chosen crossing pairs.

### Deleting possible mixed partners

Temporarily suppose every line with $C_T=0$ through $p$ has $E_T=0$. Keep all positive-charge vertices available. Of the zero-charge vertices, initially keep only those with

$$
0<a_T<2r,\qquad a_T=4\ \Longrightarrow\ r\ge5.
$$

Delete an available zero-charge vertex if it has fewer than two nonneighbors among the available vertices, raising the threshold to four if $a_T=4$. Repeat until stable.

Indeed, a mixed pair at a zero-excess line forces $\delta_T=\delta_V=1$, so the opposite line also has a mixed pair. For $E_T=0$, positive $m$ requires at least two such partners. For $a_T=4$ it requires four since $b\ne1$, and then $z>0$ gives $r\ge5$. Thus the deletion cannot remove any vertex having a mixed pair. Every small line must survive because $a_T=2$ forces $m=2$ when $E_T=0$. If a small line is deleted, the temporary supposition fails and

$$
\sum_{T\ni p}(E_T-C_T)\ge2. \tag{12}
$$

### Three small lines

Suppose three small lines $T,U,V$ through $p$ are pairwise nonadjacent in $D_p$. Either (12) holds or all three have zero excess. In the latter case all three nonedges are mixed. In fact on each of these nonedges each deficit is at least one by the obstruction of §2 in the crossing argument, and each small line has just two units to distribute.

For $T$, the two mixed pairs at $p$ have their links to **different** other fibers. There are two mixed pairs in each fiber, each with one link. The counts of links between the three pairs of fibers are therefore $1,1,1$. The match from $U\setminus\{p\}$ to a mate pair in a fiber of $T$ selects precisely the endpoint of $T$ active relative to $U$, by the four-corner description of the reverse deficit. Thus the endpoints of $T$ inactive relative to $U$ and $V$ are different. This holds cyclically.

For $T,U$ let $x_{TU}$ be the common neighbor other than $p$ of the endpoint of $T$ inactive relative to $U$ and the endpoint of $U$ inactive relative to $T$. The three such corners are distinct as each has only two neighbors in the neighborhood of $p$.

We claim $x_{TU}\sim x_{TV}$. In the fiber at $p$ relative to $T$, start with the two inactive vertices, one from $U$ and one from $V$. Take their matched images in the other two fibers. The matching between the latter two fibers must exchange the two labels. Matching a label to itself would make the original vertex active. The two corners in question come from opposite labels in different fibers, proving the claim.

Thus $x_{TU},x_{TV},x_{UV}$ form a line $L$. There are exactly two edges between $T$ and $L$, and the tips are $p$ and $x_{UV}$. A witnessing crossing center would have to be one of their two common neighbors, lying on $U$ or $V$. The grid on the $T$ side would then contain $T$ and $U$ or $T$ and $V$, a contradiction. Each of the three lines has therefore lost one potential pair at the tip $p$.

## 3. A weighted count

The constants are

$$
B=41146,\quad \eta=157494,\quad \tau=56251,\quad
\alpha=1100000,\quad \beta=-9330000 .
$$

Use the following line labels. Their intervals $[\ell_s,c_s]$ bound $a_T$.

| Label $s$ | $d_T$ | $\ell_s$ | $c_s$ |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 12 |
| 1 | 1 | 2 | 10 |
| 2 | 2 | 0 | 4 |
| 3 | 3 | 0 | 6 |
| 4 | 4 | 0 | 4 |
| 5 | 1 | 0 | 0 |
| 6 | 6 | 0 | 0 |
| 7 | 2 | 5 | 8 |

Take $U_3=U_4=22807$ and the other $U_s=0$. Use the signed matrix $F$ given by `ROWS` in the verifier, indexed from 1. Put

$$
\theta_p(T)=2B[d_T>0]+\min(2,d_T)U_{s(T)}+
\sum_{V\sim_{D_p}T} F(s(T),s(V)).
$$

The grid certificate uses the same table formats as [§4 of the crossing argument](README.md), indexed by **labels**. Compute $k=e_p+1-d_T-d_V$ with actual degrees. At a tip $q$ on a grid line $T$ let $T^\perp(q)$ be the transverse line. Set

$$
h_{G,T}=\sum_{q\in T}\big(\lambda_{G,T,q}-F(s(T),s(T^\perp(q)))\big).
$$

The grid test is

$$
\sum_{p\in G} W(G,p)+
\sum_{T\subset G}\max(\ell_{s(T)}h_{G,T},c_{s(T)}h_{G,T})
\le \sum_{\mathrm{hits\ in}\ G}
\big(U_{s(T)}+[d_T=1]Bt+\lambda_{G,T,q}\big). \tag{13}
$$

Here $t$ is the unchanged bonus of §3 in the crossing argument. Minimize separately in each cell over the recorded local types and both directions. Discard a direction hitting a line of cap zero whenever $k>0$.

To sum (13), the maximum is at least $a_T h_{G,T}$ and the $\lambda$ terms are bounded by the tip counts. For the other terms use (4) multiplied by $B$ and the total hit bound on each line. If a pair counted by $n$ is never used, these last two bounds have spare capacity

$$
2B+\min(2,d_T)U_{s(T)}
$$

on each positive-degree side $T$ of that pair. In (4) the pair contributes two units per positive-degree side to the right and none to the left. In the total hit bound each pair can supply at most $\min(2,d_T)$ hits on that side. Thus for any selection of distinct unused **sides**, with total spare capacity $S$,

$$
\sum_p\left(4Bm_p+\sum_{G\ni p}W(G,p)-\sum_{T\ni p}\theta_p(T)a_T\right)+S\le0. \tag{14}
$$

Choose an additional amount $J_p$ at each point. If the deletion test fails, take $2\tau$. Otherwise consider the triples in §2. Give a triple with at least two positive-degree lines the value 104021, a triple with just one positive line of degree three the value 58919, and all other triples zero. Take the largest value, or zero if none. These values are at most $2\tau$ and at most the spare capacity of the positive sides if the triple supplies unused pairs. Only one triple is needed at each point. A side specifies its line and tip, so sides selected at different points are distinct. We can therefore choose $S$ in (14) so that

$$
\sum_p J_p\le\tau\sum_p\sum_{T\ni p}(E_T-C_T)+S. \tag{15}
$$

The point test is

$$
4Bm_p+\sum_{G\ni p}W(G,p)-\sum_{T\ni p}\theta_p(T)a_T
+\eta D_p^*+\tau\sum_{T\ni p}C_T+J_p>\alpha e_p+\beta. \tag{16}
$$

## 4. Verifying the point test

Start with the degree-ordered seven-vertex graphs and remove duplicates under permutations within degree classes. Exclude the degree list $(0,0,4,4,4,4,4)$ by the [incidence argument of Cinna Davis](https://itsdavis.com/solved-conjectures/docs/conway-99-crossings/refinement/).

For completeness, for each pair of lines $i,j$ at $p$ let $h_{ij}$ indicate the patch consisting of those lines and the four far corners. Set $P=3I-A+J/9$. A grid gives $Ph_{ij}=0$. Conversely, zero forces internal degree four, hence degree two among the corners. A diagonal between corners consumes both available opposite-label common-neighbor slots. Indeed a corner and the opposite endpoint on either initial line already share the near endpoint on that line. There is room for only one more common neighbor with that label. Thus a diagonal would leave no second corner neighbor, so the patch is a grid. Direct counting gives $\sum_{j\ne i}h_{ij}=(A+4I)\mathbf1_{T_i}$. Apply $P$, using $P(A+4I)=0$. In the exceptional graph the five vertices of degree four form a clique. Add the resulting relations at the two isolated vertices and subtract the other five. The only term left is twice $Ph_{ij}$ on the isolated pair, forcing it to be an edge.

For each remaining graph try every label assignment. Write $N(S)$ for twice the number of nonedges inside a vertex subset $S$. By (1), $a(S)=\sum_{i\in S}a_i\ge N(S)$. Reject a label assignment only if some $N(S)$ exceeds the sum of the caps there. Record the cell types before any further tests.

Enumerate $a_i$ in the indicated intervals, skipping 1. Each nonneighbor of cap zero requires two units. More generally if $a_j<4$ on a nonedge, $\delta_i\ge1$ since $\delta_i=0$ would force $\delta_j=2$ and $a_j\ge4$. These are the lower bounds in `point_bound` and `extra`.

The following two shortcuts only discard impossible assignments or bound them from below.

* When values on $S$ are known, require $a(S)\ge N(V)-\sum_{i\in V\setminus S}c_{s(i)}$ for every $V\supseteq S$. The array `demand` computes the maximum of these bounds by adjoining one vertex at a time.
* After inserting (10), the variable part of (16) apart from $J_p\ge0$ is the sum of $(\eta-\theta_p(T))a_T+\tau C_T$. For the unassigned vertices minimize this sum retaining just the required remaining total to reach $N(\{1,\ldots,7\})$. The array `lower` uses the recurrence that tries each allowed value, subtracts it from the required total and adds its cost. Once this lower bound proves strict positivity of the margin, skip that branch. At any remaining leaf check the stronger local conditions and $J_p$.

The integer verifier checks **587 graphs**, **6,910 label assignments** and **350 cell types**. All point margins are at least 48. The 3,570 grid templates have minimum margin 72. Linear programming was used to find the tables. Checking them does not require an optimizer.

## 5. Summation

Sum (16) and use (10), (14), (15). Then

$$
495000D=(\eta+6\tau)D>9g\alpha+99\beta=495000(20g-1866).
$$

This proves $n>g+1146$. If $g\le93$, (2) gives $n\ge2079-9g\ge1242$. If $g\ge94$, we have $n>1240$ and $3\mid n$, again giving $n\ge1242$.

This is a computer-assisted argument. The code checks the finite inequalities. The graph reductions and their use in the summation have not been formalized.
