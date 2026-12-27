# A red-line identity and the bound 1,245

Suppose that an $\operatorname{srg}(99,14,1,2)$ exists. Let $n$ count unordered pairs of disjoint triangles with exactly two edges between them, and $g$ the number of induced $3\times3$ rook grids. We prove

$$
\boxed{n\ge1245}.
$$

This uses the geometry of [the crossing argument, §1–3](README.md) and the reductions in [the line-by-line excess argument, §1–4](excess.md). We give new coefficients for those reductions. **No previous numerical lower bound is needed.** A triangle is called a line. Recall that $e_p$ counts grids containing the point $p$, $d_T$ counts grids containing the line $T$, and $m_p$ counts unordered pairs of grids meeting just at $p$. A line with $d_T=6$ is red. Keep the notation

$$
D=2(n-2079+9g)=\sum_p D_p^*\ge0,\qquad M=\sum_p m_p\le n,\qquad 3\mid n.
$$

The bound on $M$ follows from (4) and $\sum_p\sum_{T\ni p}a_T=2n$. See the [Chinese version](incidence.zh.md).

## 1. How grid counts transfer along red lines

Write $r_p$ for the number of red lines through $p$, $R$ for their total number, and $j(G,p)$ for the number of red lines **in $G$ that do not contain $p$**. A point has four neighbors in each grid containing it and exactly one in each other grid. Therefore

$$
\sum_{q\sim p}e_q=g+3e_p.
$$

For a red line $T$, its six grids partition the 36 neighbors off $T$ into sets of six. Sum the last equality over the three points of $T$. Subtract the two contributions from within $T$ for each point. This gives

$$
\sum_{G\supset T}\ \sum_{q\in G\setminus T}e_q=3g+\sum_{q\in T}e_q .
$$

Sum over all red lines and use $\sum_p r_p=3R$ to obtain

$$
\sum_G\sum_{p\in G}e_p j(G,p)=\sum_p r_p(g+e_p). \tag{17}
$$

The left side can be evaluated using the data already attached to a grid cell. If its row and column are $T,V$, then $e_p=k+d_T+d_V-1$ and $j(G,p)$ is the number of red grid lines minus $[d_T=6]+[d_V=6]$.

We will also need

$$
2m_p\ge30(r_p-1)+2(e_p-6),\qquad 90R\le 2n+4158-18g. \tag{18}
$$

For $r_p=0$ the first right side is nonpositive. For $s=r_p\ge1$, keep just the edges of $D_p$ incident to at least one of the $s$ universal vertices. In this subgraph $e=6s-\binom{s}{2}$ and $m=\binom{e}{2}-15s-(7-s)\binom{s}{2}$, giving $m=0,20,48,75,95,105,105$ in order. The inequality holds at these values. Adding any missing edge increases $m$ by at least one, since it is disjoint from an edge of a universal vertex. Sum over the 99 points and apply $M\le n$ to get the second inequality.

## 2. Two local improvements

Keep the charge $C_T$, the excess $E_T$, the active count $h_T=12-2d_T-a_T$ outside grids and the small lines of [the excess argument](excess.md). As there, at a point $p$ first assume $E_T=0$ for every line through $p$ with $C_T=0$.

* Before the deletion test, consider each small line with exactly two candidates among its nonneighbors in the initial available set. It needs both as mixed partners. If a zero-charge line $V$ is required at least once, then its common mixed count $m$ is positive and satisfies $m\le h_V-2$ since $h_V=m+2z$ with $z\ge1$. More than $h_V-2$ requirements at $V$ refute the assumption. As with a failed deletion test, take $J_p=2\tau$ in this case.
* Each contribution to $D_p^*$ occurs twice among the $E_T$ for $T\ni p$. Thus $\sum_{T\ni p}E_T\ge2D_p^*$. Replace $\tau\sum C_T+J_p$ in the point test by
  $$
  L_p=\max\left(\tau\sum_{T\ni p}C_T+J_p,\ 2\tau D_p^*\right).
  $$
  The spare capacity argument of (15) is pointwise before summation. The first entry of the maximum is bounded by $\tau\sum_{T\ni p}E_T$ plus spare capacity on the unused sides selected at $p$. The second needs no spare capacity. Hence $\sum_p L_p\le6\tau D+S$ with the same meaning of $S$ as in (14).

When neither partner test fails, $J_p$ is the largest available triple bonus, or zero. The four entries $\rho_1,\ldots,\rho_4$ correspond to a single positive degree 1, 2 or 3 in the triple, or at least two positive degrees. We check $0\le\rho_i\le2\tau$ and $\rho_i\le 2B+\min(2,i)U_i$ for $1\le i\le3$, $\rho_4\le4B$. A positive side in a small triple has label equal to its degree.

## 3. The two inequalities

Take a reference value $g_0$ and a nonnegative multiplier $\gamma$. In the grid test (13) replace $W(G,p)$ by $W(G,p)-\gamma e_pj(G,p)$. In the point test use the original $W$ and check

$$
4Bm_p+\sum_{G\ni p}W(G,p)-\sum_{T\ni p}\theta_p(T)a_T
+\eta D_p^*+L_p-\gamma r_p(g_0+e_p)>\alpha e_p+\beta. \tag{19}
$$

The cell key uses $\min(2,r_p)$ as before. The last term uses the full value $r_p$.

To see the sign of the correction, (14) with the new grid weights bounds the sum of the first three terms of (19) by $\gamma\sum_{G,p}e_p j(G,p)-S$. Subtract $\gamma\sum_p r_p(g_0+e_p)$ and apply (17). The result is $3R\gamma(g-g_0)-S$. Adding the excess terms gives

$$
Q D>9g\alpha+99\beta-3R\gamma(g-g_0),\qquad Q=\eta+6\tau. \tag{20}
$$

## 4. Finite certificates and conclusion

For each reference, the [coefficient files](incidence/) contain $g_0,\alpha,\beta,B,\eta,\tau,\gamma$ on the first line, then the four bonuses, seven $U$ entries and seven rows of $F$. Labels are indexed from 1 as in the excess argument. The cell and tip files have the formats of the crossing argument. Each table has 350 cell types. The following entries are exact integers.

| $g_0$ | $\alpha$ | $\beta$ | $B$ | $\eta$ | $\tau$ | $\gamma$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 93 | 10000000 | −84520000 | 341362 | 2000000000 | 2000000000 | 75823 |
| 94 | 10000000 | −84670000 | 355763 | 1279936 | 504344 | 74818 |

Assume $n\le1242$. Then $D\ge0$ implies $g\ge93$.

* At $g=93$ we must have $D=0$. For $g_0=93$, (20) would give $0>2520000$.
* At $g\ge94$, (18) gives $R\le55$ and $D\le18+18(g-94)$. For $g_0=94$ we have $Q=4306000$. The right side of (20) minus $QD$ is at least $162000+147030(g-94)>0$, again impossible.

Now $3\mid n$ proves $n\ge1245$.

## 5. Reproduction

Run [the Python verifier](incidence.py) in this directory with Python 3.10 or later. The standard library suffices.

```sh
python -B incidence.py
```

It uses the common routines in [excess.py](excess.py) and generates 587 graph representatives and 6,910 label assignments. For a second check, [the C++20 verifier](incidence/audit.cpp) starts with all $2^{21}$ edge sets. It enumerates the inactive counts directly, without pruning by the objective. It checks 325,484,332 assignments against both certificates. Each implementation checks 3,570 grid templates per certificate.

```sh
cd incidence
g++ -std=c++20 -O3 audit.cpp -o audit
./audit
```

| $g_0$ | Python point lower bound | C++ minimum point margin | Minimum grid margin in both |
| ---: | ---: | ---: | ---: |
| 93 | 251 | 7873 | 615 |
| 94 | 76 | 1689 | 555 |

The Python bounds can be smaller because a branch is closed as soon as its lower bound is positive. Both checks use the same coefficient files. These are two implementations of the finite verification. The graph reductions and summation are written arguments and have not been formally verified.
