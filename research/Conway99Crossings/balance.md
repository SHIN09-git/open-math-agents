# Balancing line excess and triple obstructions

In a putative $\operatorname{srg}(99,14,1,2)$, let $n$ count unordered pairs of disjoint triangles with exactly two joining edges, and $g$ count induced $3\times3$ rook graphs. We obtain

$$
\boxed{D>18g-1626,\qquad n\ge1269.}
$$

Here $D=2(n-2079+9g)$. [中文证明](balance.zh.md)

We use the [geometric reductions](README.md#1-lines-grids-and-deficits), [line excess and weighted count](excess.md), [two local improvements](incidence.md#2-two-local-improvements), [ruling corrections](ruling.md) and [patch and projection tests](patch.md). Two new structural inputs are the [nineteen-point configuration](triple.md) and the [four-patch obstruction](cycle.md). We need only the tables in [cycle/](cycle/).

## 1. Two active triangles

Fix a line $T$. Outside the $d_T$ grids on it write $r=6-d_T$, $a=a_T$ and $h=2r-a$. Recall that a mate pair in a fiber is double, mixed or active according as it has two, one or zero inactive members. A link is a matching taking one mate pair to another. The excess $E_T$ counts missing link incidences, with allowances two, one and zero on the three classes respectively. It is at least the charge $C_T$ and has the same parity. See [(10)–(11)](excess.md#1-where-the-excess-occurs).

Suppose $h=2$. In each fiber the two active vertices are either in different pairs (type X) or mates (type Y).

| Fiber | Double | Mixed | Active |
| --- | ---: | ---: | ---: |
| X | $r-2$ | 2 | 0 |
| Y | $r-1$ | 0 | 1 |

There is at most one Y. Two such fibers would give a link between active pairs outside grids, impossible by (1). At a Y fiber at least one incidence of a double pair is lost to each of the other fibers, since each has one fewer double pair. Thus the point $p$ under a Y fiber has $D_p^*\ge2$. If $D_p^*=0$, there must be two mixed pairs at this fiber, each facing deficit one on the other line.

**The case $(d_T,a_T)=(3,4)$.** Call such a line a B-line. If $E_T=C_T=2$, there is exactly one Y. Indeed, with three X fibers the six mixed pairs have at most two links altogether. Each link uses two vertices of one of the two active triangles and a mixed pair has at most one link. At least two incidences are missing here, so all double pairs must have both links. There is only one double pair per fiber. This would give another grid or a $K_{3,3}$.

Consequently both losses occur at Y. The mixed pairs in the two X fibers link to one another. The single double pair in each X links to the other X and to one of the two doubles in Y. They hit **different** doubles in Y, since otherwise three linked pairs would again close up to a grid or $K_{3,3}$. In the order (deficit of $T$, opposite deficit), the three nonedges therefore give

$$
\begin{array}{c|ccc}
X &(1,1)&(1,1)&(2,0)\\
Y &(2,1)&(2,1)&(0,2).
\end{array} \tag{27}
$$

In either case exactly two opposite deficits are one.

If $D_p^*>0$ and the only positive-charge line through $p$ is a B-line, then

$$
\sum_{T\ni p}(E_T-C_T)\ge4. \tag{28}
$$

Indeed if that line has $E_T\ge4$, it contributes at least two and some other line on a positive-excess pair contributes at least two. Otherwise use (27). At X a positive-excess pair avoids the B-line. At Y two different zero-charge lines meet it with positive excess. Either way two zero-charge lines have $E\ge2$.

## 2. Required partners at one point

Test the temporary assumption $E_T=C_T$ for all seven lines through $p$. Failure implies $\sum_{T\ni p}(E_T-C_T)\ge2$ by parity.

A line is required if it is small ($a=2,d\le3$), a B-line, or has $h=2$ when $D_p^*=0$. Each needs at least two nonneighbors whose **opposite** deficits are one. This follows from the zero-excess description for small lines and §1 for the others. Only [unrestricted nonedges](patch.md#1-when-a-directed-deficit-cannot-be-one) are eligible, i.e. $9+d_i+d_j>e_p$.

Initially keep every positive-charge line, and every zero-charge line with $0<a<2r$ and either $a\ne4$ or $d\le1$. This includes every possible supplier of a deficit one, by the [zero-excess description](excess.md#1-where-the-excess-occurs).

1. When a required line has just two eligible candidates among the initial lines, mark both. If a zero-charge line receives more than $h-2$ marks, the assumption fails. Its mixed count would be positive, hence at most $h-2$.
2. Retain nonrequired positive-charge lines unconditionally. Delete any other line with fewer than two remaining eligible candidates, raising the threshold to four on zero-charge lines with $a=4$. Repeat to stability. A zero-charge line supplying one must itself have at least two mixed pairs, or four when $a=4$, and its opposite deficits there are one. Thus losing any required line disproves the assumption.

**A forced triangle.** Suppose a B-line $T$ has two surviving eligible small partners $U,V$ which are nonadjacent in $D_p$. If $T$ has just two candidates, or $U,V$ each have just two, the assumption fails.

To prove this, the small lines must use a deficit at least one each against one another by the [small inactive-set lemma](README.md#2-a-local-obstruction-for-small-inactive-sets). Their excess is zero, so this pair is mixed on both sides. The candidate counts now force both $TU,TV$ to be mixed on both sides as well. In particular $T$ is at X in (27).

For each of these three pairs let $x_{ij}$ be the isolated corner in its four-corner graph. The [exchange of the two inactive labels](excess.md#2-two-tests-at-one-point) at $U$ and at $V$ shows that $x_{UV}$ is adjacent to both $x_{TU}$ and $x_{TV}$. This exchange only uses zero excess on the small line doing the exchange.

Relative to $T$, the two mixed pairs over $p$ link to the other X. The isolated corner for each is its inactive member's image in Y, the fiber to which the pair does not link. The double pair over $p$ maps to a double pair in Y. The only two inactive vertices left there are mates. Thus $x_{TU},x_{TV}$ are adjacent and have two common neighbors, the base point of Y and $x_{UV}$. This contradicts $\lambda=1$.

## 3. From local losses to one inequality

Exclude the two impossible families in [(31)](cycle.md#7-two-impossible-families). For each point, reject a triple of pairwise nonadjacent lines with $a=2$ if any has degree above two, by [the triple lemma](triple.md#1-the-forced-edges). Put $I_p=1$ if some such triple fails the assignment test in [§2 of that lemma](triple.md), and zero otherwise. Define

$$
K_p=\sum_{\substack{T\ni p\\a_T=2,\ d_T\le2}}b_p(T).
$$

Since $\sum I_p\le N$, [(23)](triple.md#4-global-count) gives

$$
\sum_p\left(2I_p-\min(D_p^*,K_p)\right)\le0. \tag{29}
$$

Take the largest applicable $J_p$ among zero, the earlier [triple bonuses](incidence.md#2-two-local-improvements) and the following amounts.

| Condition | Amount |
| --- | ---: |
| The test in §2 fails, $I_p=1$, or the [positive-charge clique test](ruling.md#3-positive-excess-on-a-nonedge) applies | $2\tau$ |
| (28) applies | $4\tau$ |
| Any of the three multisets with [bound (26) in §§3–6](cycle.md#3-a-seven-line-consequence) occurs | $6\tau$ |

Each amount is bounded by $\tau\sum_{T\ni p}(E_T-C_T)$ except that a triple bonus may use spare crossing capacity. In particular $I_p=1$ forces positive excess on a zero-charge line. As before set

$$
L_p=\max\left(\tau\sum_{T\ni p}C_T+J_p,\ 2\tau D_p^*\right).
$$

Use exactly the [grid test with projection prices](patch.md#3-inserting-the-bounds-into-the-grid-test) with the new coefficients. The point inequality is

$$
\begin{aligned}
4Bm_p+\sum_{G\ni p}W(G,p)-\sum_{T\ni p}\theta_p(T)a_T
+\eta D_p^*+L_p-3\mu r_p\\
{}+\omega\big(2I_p-\min(D_p^*,K_p)\big)>\alpha e_p+\beta .
\end{aligned} \tag{30}
$$

Here $r_p$ counts red lines at $p$. The [coefficients](cycle/bound_coefficients.txt), [cell weights](cycle/bound_cells.txt), [tip prices](cycle/bound_tips.txt) and [projection prices](cycle/bound_axes.txt) use the formats in [the patch argument](patch.md#4-certificate-and-summation). The additional multiplier $\omega$ is in both programs.

$$
\begin{aligned}
\alpha&=6600000,&\beta&=-54200000,&B&=112729,\\
\eta&=710268,&\tau&=431622,&\mu&=238270,&\omega&=210330.
\end{aligned}
$$

Set $Q=\eta+6\tau=3300000$. Sum (30) as in [the ruling argument](ruling.md#2-local-tests-and-summation). The grid terms and the red-line correction leave at most the negative of the spare capacity used by the triple bonuses. The sum of $L_p$ is at most $6\tau D$ plus that capacity. The last correction sums to at most zero by (29). Hence

$$
QD>9g\alpha+99\beta=Q(18g-1626).
$$

Substitution of $D=2n-4158+18g$ cancels the grid count. We obtain $2n>2532$. Since $3\mid n$, it follows that $n\ge1269$.

## 4. Reproduction

Run either check from this directory. Both use integers and need no optimization package.

```sh
python -B cycle.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --cycle
```

The [Python check](cycle.py) uses $\eta-\omega$ on $D_p^*$ and restores $\omega(2I_p+\max(0,D_p^*-K_p))$ on completed assignments. This remainder is nonnegative, so pruning with the reduced coefficient is valid. It covers 587 point graphs, 6,910 label assignments and 350 cell types, with point margin at least **9**. The [C++20 check](incidence/audit.cpp) directly evaluates the correction. It tests 325,199,397 assignments and finds exact minimum point margin **1,009**. Of the 3,570 grid templates, 489 fail the forced-zero condition. Both programs find minimum margin **537** on the remaining 3,081.
