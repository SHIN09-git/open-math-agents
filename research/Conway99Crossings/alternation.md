# An alternating cycle of oriented patches is impossible

**Theorem.** At a point $p$ of a putative $\operatorname{srg}(99,14,1,2)$, let $a,b,c,d$ be four distinct lines through $p$. Suppose the four pairs $ab,bc,cd,da$ are [oriented](cycle.md), meaning that the two directed deficits in each pair are $0$ and $2$ in some order. Then
$$
v_{ab}=-v_{bc}=v_{cd}=-v_{da}
$$
is impossible. The directions can be arbitrary. There is no condition on the other three lines or on the excess at $p$.

[中文证明](alternation.zh.md) · [Definitions of the patches](patch.md) · [Application to the integer certificate](balance.md)

## 1. Locating the positive entries

Write $X_{ij}$ for the four far corners of lines $i,j$. Each corner has precisely two neighbors in $N(p)$, one on each line. All 21 arrays partition the 84 nonneighbors of $p$. With $h_{ij}$ the indicator of the nine-point patch and $P=3I-A+J/9$, put $v_{ij}=Ph_{ij}$. On an oriented array the two side edges are parallel and there is no diagonal. The vector $v_{ij}$ is one on $X_{ij}$ and zero at $p$ and its neighbors. Since the patch has 16 edges,
$$
\|v_{ij}\|^2=7h_{ij}^{\mathsf T}Ph_{ij}=7(27+9-32)=28.
$$

Suppose the equalities in the theorem hold, with common value $v$. The four cycle arrays contribute sixteen entries $+1,-1,+1,-1$ in groups of four. Any other array using a cycle label contributes only zeros. In fact a corner with label $a$ sees one point of line $a$, so both $v_{ab}$ and $v_{da}$ are nonpositive there if the corner is outside these two patches. They are opposites.

Let $Y$ consist of the twelve corners on the three remaining labels. Both $v$ and $-v$ are at most one there, by the exterior formula $v_{ij}(x)=1-|N(x)\cap\operatorname{supp}h_{ij}|$. The squared norm forces all twelve entries to have absolute value one. Since $\sum_x v(x)=0$, precisely **six points** of $Y$ are positive. Call this set $S$.

## 2. Four binary choices

Every $x\in S$ sees two corners of $X_{bc}$ and two of $X_{da}$. Indeed, $v_{bc}(x)=v_{da}(x)=-1$, and $x$ has no neighbors on the four cycle lines. Each of these two arrays consists of two disjoint edges. The endpoints of each edge already have a common neighbor on a cycle line. Thus $x$ must choose exactly one endpoint of each of the four edges. Order the edges and label their two ends $0,1$ to encode $x$ by a binary word of length four.

In addition, $x$ sees two of the six off-centre endpoints of the three remaining lines. Count common neighbors of the fifteen pairs in $S$ using only these six endpoints and the eight corners in the four binary choices.

| Possible common neighbors | Incidences from $S$ | Lower bound on pair contributions |
| --- | ---: | ---: |
| Eight corners in $X_{bc}\cup X_{da}$ | $6\cdot4=24$ | $8\binom32=24$ |
| Six off-centre endpoints | $6\cdot2=12$ | $6\binom22=6$ |

For a fixed total number of incidences, the sum of $\binom t2$ is smallest when the loads $t$ differ by at most one. The sum of the two lower bounds is **30**, exactly $2\binom62$. Hence each of the six endpoints has load two, every pair in $S$ has two common neighbors and the table accounts for all of them.

## 3. Parity

Two distinct corners share at most one of their two off-centre endpoints, since those endpoints determine the corner. Each $x\in S$ shares an endpoint with exactly two other points of $S$, one for each endpoint. For a pair sharing an endpoint the words agree in one coordinate. Otherwise they agree in two. Thus each word has Hamming distance three from exactly two other words and distance two from the other three.

Odd distance is equivalent to different parity of the number of ones. The two parity classes would each have size two, but there are six words. This proves the theorem.

As a check, one can dispense with the load-two conclusion in the last step. No six length-four words have all mutual distances in $\{2,3\}$. Translate one word to zero by flipping coordinates. The weight-two words are pairwise intersecting as two-subsets, hence number at most three. Any weight-three word must omit a coordinate present in every weight-two word, to avoid distance one. If there are two or three weight-two words, at most one weight-three word is available. If there is one, at most two are available. If there are none, at most four are available. In every case the total including zero is at most five.

This single argument can replace the separate contradictions after an alternating cycle has been found in [the patch calculations](cycle.md) and [the mate-matching argument](neighbors.md). The more general [support estimate](support.md) for a ternary eigenvector of squared norm 28 is not needed here.
