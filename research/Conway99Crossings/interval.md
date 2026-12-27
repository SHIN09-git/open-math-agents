# Equality at 1,272 forces exactly 92 grids

[中文证明](interval.zh.md) · [Bound of 1,272](balance.md) · [Python](interval.py) · [C++20](incidence/audit.cpp) · [Tables](interval/)

In a putative $\operatorname{srg}(99,14,1,2)$, let $n$ count unordered pairs of disjoint triangles with exactly two joining edges and let $g$ count induced $3\times3$ rook graphs. Then

$$
\boxed{n=1272\ \Longrightarrow\ g=92,\qquad D=2(n-2079+9g)=42.}
$$

This is a necessary condition for equality. We use [the point and grid tests of (30)](balance.md) with an additional term linking the points of one line. Two sets of integer tables rule out $g\le91$ and $g\ge93$ respectively.

## 1. Using the contraction bound

Put $\Delta_p=\sum_{T\ni p}(E_T-C_T)$. In $J_p$ of (30), allow $2\tau$ from [the second list of §5](neighbors.md), $6\tau$ from [the oriented configurations in Sections 3–4](extremal.md), and the stated lower bounds on $\tau\Delta_p$ from [the last-pair rules](matching.md). Exclude the impossible cases proved in these two new notes. As before, take only the largest applicable amount.

Let $S$ be the union of the points in [the contraction argument](contraction.md) and [its extension in §1](extremal.md). Let $z_p$ count the lines of type $(0,0)$ through $p$, with $Z$ such lines in the whole graph. Equation (37) gives

$$
\sum_p(3\mathbf1_S(p)-z_p)=3|S|-3Z\le\frac12\sum_{p\in S}\Delta_p.
$$

For $0\le t\le2\tau$, add $t(3\mathbf1_S(p)-z_p)$ to the left of (30). For each $p\in S$, the local excess $D_p^*$, all charges $C_T$ and $J_p$ vanish. Thus none of the available $\tau\Delta_p$ at these points has been used. The new terms sum to at most $\tau\sum_{p\in S}\Delta_p$, covered by precisely this unused amount. The other points and the triple bonuses are unchanged. For $Q=\eta+6\tau$, summation therefore still gives

$$
QD>9\alpha g+99\beta . \tag{38}
$$

## 2. Two affine inequalities

Both tables use $\alpha=10000000$. If $n=1272$, then $D=18g-1614$. Thus (38) requires $F(g)=9\alpha g+99\beta-Q(18g-1614)<0$.

| Table | $\beta$ | $\eta$ | $\tau$ | $t$ | $Q$ | Slope of $F$ | Endpoint |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| low | −81307004 | 1263832 | 757564 | 383258 | 5809216 | −14565888 | $F(91)=1185420$ |
| high | −82386304 | 1207889 | 371668 | 0 | 3437897 | 28117854 | $F(93)=7482084$ |

The first row rules out every $g\le91$, the second every $g\ge93$. Hence $g=92$ and $D=42$. In particular $\sum_T E_T=84$, so at least 147 of the 231 lines have zero excess.

## 3. Reproduction

Run either test from this directory. Both use integers and require no optimization package. Each table set has the format used for (30) with an additional `rate.txt` giving $t$.

```sh
python -B interval.py
cd incidence
g++ -O3 -std=c++20 audit.cpp -o audit
./audit --interval
```

Python uses branch and bound on 587 point graph representatives, 6,910 labelings and 350 cell types. The cost for each label already includes its contribution to $-t z_p$, so early pruning remains valid. C++ evaluates all 325,199,024 retained assignments. Both test 3,570 grid templates, of which 489 fail the forced-zero condition.

| Table | Python point margin lower bound | C++ exact point minimum | Minimum grid margin on 3,081 templates |
| --- | ---: | ---: | ---: |
| low | 1 | 3845 | 640 |
| high | 279 | 3556 | 630 |

The two implementations cross-check the finite inequalities. The graph reductions are the mathematical lemmas linked above.
