# Counting both tips gives 104 without a weight table

[中文](slots.zh.md) · [102 with a red line](red_rows.md) · [Diagonal lemma](grid104.md) · [Python](slots.py) · [C++20](slots.cpp) · [Index](README.md)

**Theorem.** In a putative $\operatorname{srg}(99,14,1,2)$ the number $g$ of induced $3\times3$ rook graphs satisfies

$$
\boxed{g\le104.}
$$

Call rook graphs grids and triangles lines. If some line lies on six grids, it is red and the [row-sum argument](red_rows.md) already gives $g\le102$. We may assume there are no red lines.

The [first proof](grid104.md) bounds repeats by guessing possible target blocks in each point graph and weighting point-grid incidences. Here we count the same pairs of tips from both directions, yielding a global inequality with a finite check on seven-vertex graphs alone.

## 1. Repetitions as arrows

We use the derivations in [Sections 1 and 2 of the first proof](grid104.md). The point graph $D_p$ joins the seven lines through $p$ when they share a grid. Let $e_p,m_p,n_i(p)$ count edges, unordered pairs of disjoint edges, and vertices of degree $i$ respectively. The degree $d_T$ of a line $T$ is the number of grids containing it, at most four in the absence of red lines.

Each pair of disjoint edges gives one crossing, hitting four lines. Let $h(T,q)$ count hits on $T$ with tip $q\in T$. Sum unused hits by degree,

$$
L_d=\sum_{T:\,d_T=d}\ \sum_{q\in T}
\big(\min(2,d)(12-2d)-h(T,q)\big)\ge0.
$$

Put $\Phi_p=\sum_{T\ni p}\min(2,d_T)(12-2d_T)-4m_p$. Then $\sum_p\Phi_p=\sum_d L_d$ and $\sum_p e_p=9g$.

For $d_T=2$, write $I,J$ for its two neighbours in $D_q$. A repetition $(T,q,p)$ occurs if two lines $U,V$ through the opposite tip $p$ each pair with $T$ twice. The common neighbours $s,t$ of $p,q$ lie one on $I$ and one on $J$. The four choices of $s,t$ each determine a position $p$. At most two partners can be used twice at one position. If $b(T,q)$ positions give repetitions then $h(T,q)\le8+4+b(T,q)$. Writing $B$ for all repetitions,

$$
L_2\ge4\sum_p n_2(p)-B. \tag{1}
$$

For a pair $f$ of lines through $p$, choose one endpoint other than $p$ from each and take their common neighbour other than $p$. The four choices give a block $X_f(p)$. These blocks partition the non-neighbours of $p$. Represent a repetition in $D_p$ by an arrow

$$
f=\{U,V\}\longrightarrow v=\{ps,pt\},
$$

where $ps$ denotes the line containing the edge $ps$. The required facts are as follows.

* The source $f$ is a nonedge and $v$ is a two-element subset of its common neighbourhood. The two points of $T$ other than $q$ occupy a diagonal edge of $X_f(p)$. This edge determines the repetition uniquely, and $q\in X_v(p)$.
* An arrow is open if $v$ is a nonedge, closed otherwise. It is open exactly when $I,J$ are nonadjacent in $D_q$. Indeed $s,t$ are nonadjacent with common neighbours $p,q$, so a grid on $ps,pt$ exists exactly when one on $I,J$ exists.
* By the [diagonal lemma](grid104.md) the tip $q$ of an open arrow in $X_v(p)$ cannot be a diagonal endpoint of any arrow leaving $v$. The lemma uses that a nonedge has at most three common neighbours in a point graph.

## 2. Count distinct ordered pairs, then their extra uses

Let $B_o,B_c$ count open and closed arrows. In $D_p$ put

* $F_p$ equal to the set of nonedges whose endpoints have at least two common neighbours, with $c_p=|F_p|$.
* $a_p$ equal to the number of these nonedges whose common neighbourhood contains an edge. This statistic is separate from the inactive count of a line.
* $\tau_p(v)$ equal to the number of degree-two vertices with neighbourhood exactly $v$ for a nonedge $v$. Set $s_p=\sum_{v\text{ a nonedge}}(\tau_p(v)-1)_+$, where $x_+=\max(0,x)$.

**Key inequalities.**

$$
3B_o+2B_c\le4\sum_p(c_p+s_p),\qquad B_c\le2\sum_p a_p. \tag{2}
$$

The second inequality holds because a source that can target an edge has at most two diagonals. For the first we distinguish repetitions $(T,q,p)$ from ordered pairs of tips $(p,q)$.

**At $p$.** Every open target $v$ also lies in $F_p$, since both elements of $f$ are common neighbours of its endpoints. Write $\sigma_p(v)$ for the number of arrows leaving $v\in F_p$, including closed arrows. They use $2\sigma_p(v)$ distinct diagonal endpoints in $X_v(p)$. The diagonal lemma leaves at most $4-2\sigma_p(v)$ possible distinct tips $q$ in that block. The number of **distinct ordered pairs** used by open arrows is thus at most

$$
\sum_p\sum_{v\in F_p}(4-2\sigma_p(v))=4\sum_p c_p-2B.
$$

**At $q$.** Given $(p,q)$, the common neighbours $s,t$ determine $v'=\{qs,qt\}$. For an open arrow this is a nonedge of $D_q$. Each use of the pair requires a different degree-two line $T$ with neighbourhood exactly $v'$ in $D_q$. The number of uses beyond the first is at most $(\tau_q(v')-1)_+$. For fixed $q,v'$, all possible $p$ lie in the four-point block $X_{v'}(q)$. Hence the total number of extra uses is at most $4\sum_q s_q$.

Adding gives $B_o\le4\sum_p c_p-2B+4\sum_q s_q$. Substitute $B=B_o+B_c$ to obtain (2), and then

$$
3B\le\sum_p\big(4(c_p+s_p)+2a_p\big). \tag{3}
$$

## 3. One integer on a seven-vertex graph

Suppress the subscript $p$. Put $H=3n_1+2(c+s)+a$. The only local inequality to check is

$$
\boxed{H\le 3e^2-56e+276.} \tag{4}
$$

The domain consists of graphs on seven vertices with maximum degree at most four and at most three common neighbours on each nonedge. Maxima are taken separately in each column.

| $e$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum $H$ | 0 | 6 | 12 | 18 | 18 | 18 | 15 | 18 | 18 | 15 | 16 | 17 | 21 | 20 | 21 |
| Right side | 276 | 223 | 176 | 135 | 100 | 71 | 48 | 31 | 20 | 15 | 16 | 23 | 36 | 55 | 80 |

For instance `03 14 25 26 35 36 45 46 56` has $e=9$ and two leaves 0 and 1. The nonedges $23,24,34$ have common neighbours 5 and 6 with $56$ an edge. We have $c=a=3,s=0$, so $H=15$ gives equality.

Using $m=\binom e2-\sum_i n_i\binom i2$ and $\sum_i i n_i=2e$, rewrite (4) as

$$
58e+3\Phi-12n_2+4(c+s)+2a
=2(56e-3e^2+H)\le552.
$$

Sum over all 99 points and apply (1) and (3) to obtain

$$
99\cdot552\ge522g+3(L_1+L_3+L_4)\ge522g.
$$

Since $522\cdot105-99\cdot552=162$, we have $g\le104$. At $g=104$ this also gives $L_1+L_3+L_4\le120$. $\square$

## 4. Reproduction

[Python](slots.py) generates edge sets for each sorted degree list, keeping 11,133 graphs in fixed degree order. Each contributes $7!/\prod_i n_i!$ to the labelled distribution. For $s$, list the open neighbourhood pairs of degree-two vertices whose two neighbours are nonadjacent, then subtract the number of distinct pairs from the length of the list.

[C++20](slots.cpp) ranges over all $2^{21}$ edge sets and counts degree-two common neighbours of each nonedge to obtain $\tau$. It counts disjoint edges directly and checks the original expression as well as the simplification. Both use only standard libraries. Run in this directory.

```sh
python3 -B slots.py
g++ -std=c++20 -O3 slots.cpp -o slots
./slots
python3 -B slots.py --hist > python.txt
./slots --hist > cpp.txt
cmp python.txt cpp.txt
```

The 115 space-separated rows of $e,H$ and the number of labelled graphs agree byte for byte. The 1,021,888 labelled graphs include 5,670 equality cases at $e=9$ and 6,300 at $e=10$. These computations verify (4) and its arithmetic. The correspondence with arrows and the global count are mathematical arguments.
