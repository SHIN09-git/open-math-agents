# A weighted configuration on nineteen points

This note gives structural restrictions independent of the numerical certificates. We use the notation of [the crossing count](README.md#1-lines-grids-and-deficits), the [line excess](excess.md#1-where-the-excess-occurs) and the [nine-point identities](patch.md#1-when-a-directed-deficit-cannot-be-one). [中文说明](triple.zh.md)

Consider three lines $T,U,V$ at a point $p$. Assume that they are pairwise nonadjacent in $D_p$ and that

$$
a_T=a_U=a_V=2.
$$

Call this configuration a **triple**. The lines need not have the same number of grids. We prove the following.

* Each of them lies in at most **two** grids.
* Their three nine-point patches cover a set of nineteen points. With weights $3,2,1$ on the centre, the six other line points and the twelve corners respectively, each exterior point sees weight **three**.
* If all three lines have zero excess, they require an assignment to three of the four remaining lines, with possible repetitions, subject to the rules of §2. The number of triples failing this assignment test, summed over all points, is at most $D/2$.

## 1. The forced edges

At $T$ each of the two nonneighbors $U,V$ requires a positive deficit by the [small inactive-set obstruction](README.md#2-a-local-obstruction-for-small-inactive-sets). The total is two, so both deficits are one. The same holds at $U,V$. In each patch there are two side edges meeting at a corner and no diagonal, by [the patch lemma](patch.md#1-when-a-directed-deficit-cannot-be-one). Denote the isolated corner of the $T,U$ array by $x_{TU}$. It is adjacent to the endpoint of $T$ inactive relative to $U$ and the endpoint of $U$ inactive relative to $T$.

In the fiber of $T$ over $p$ the two inactive vertices are one on $U$ and one on $V$. The other two fibers contain their images under the matchings. The matching between these latter fibers exchanges the two labels, since keeping either label fixed would give an active triangle. Thus there are two edges from the $T,U$ corners to the $T,V$ corners, each joining corners with **different** endpoints on $T$. There are two more such edges for each of $U,V$.

For example $x_{UV}$ has a neighbor among the $T,U$ corners by this exchange at $U$, and one among the $T,V$ corners by the exchange at $V$. It also sees the corresponding endpoints on $U,V$. For $v_{ij}=Ph_{ij}$, where $P=3I-A+J/9$ and $h_{ij}$ is the patch indicator, it follows that

$$
v_{TU}(x_{UV})\le-1,\qquad v_{TV}(x_{UV})\le-1.
$$

The other four terms of $\sum_{B\ne T}v_{TB}(x_{UV})=0$ are at most one each, and a grid contributes zero. Hence $T$ has at least four nonneighbors. This proves $d_T\le2$ and similarly for $U,V$.

The twelve corners are distinct because the two common neighbors of a corner with $p$ determine its labels. Let $h=h_{TU}+h_{TV}+h_{UV}$, supported on the nineteen points. We have $\sum h=27$ and $\|h\|^2=45$. The known edges give the following sum of products of endpoint weights.

| Edges | Contribution |
| --- | ---: |
| Centre to line points | $6\cdot3\cdot2=36$ |
| Three mate pairs on the lines | $3\cdot2^2=12$ |
| Corners to their two line points | $24\cdot2=48$ |
| Side edges in the three corner arrays | $3\cdot2=6$ |
| Exchanges between different arrays | $3\cdot2=6$ |
| Total | $108$ |

The identity $P^2=7P$ implies

$$
0\le \|Ph\|^2/7=h^\top Ph
=3\cdot45+27^2/9-h^\top Ah\le216-2\cdot108=0.
$$

Thus these are **all** the edges on the support and $Ph=0$. In particular $Ah=3h+3\mathbf1$.

In each of the other two fibers at $T$ the two inactive images cannot be mates. That would add an edge between different arrays at the same endpoint of $T$. In the fiber at $p$ they are already on different lines. Therefore in **every** fiber the two inactive vertices lie in different mate pairs. Each such mixed pair has at most one link, where a link means a matching that preserves the mate pair. Both mixed pairs over $p$ have a link. Thus there are two or three links in total outside grids and $E_T=6-2f$ is either two or zero by (11).

## 2. The assignment when all three excesses vanish

For $S$ one of $T,U,V$, seek an outside line $W_S$ through $p$, meaning one of the remaining four lines. Write $\bar N(W)$ for the nonneighbors of $W$ in $D_p$, excluding $W$. The necessary rules are

1. $W_S$ is a nonneighbor of $S$.
2. For each other member $S'$ of the triple, $\bar N(W_S)\setminus\{S,S'\}$ is nonempty.
3. If $W_S=W_{S'}$ for two different members, this outside line has degree at most two.

To prove necessity, suppose $E_T=E_U=E_V=0$. At $T$ each fiber has two mixed pairs, each linked once. Thus there is one link between each pair of fibers. The links out of the fiber over $p$ go to different fibers. Their targets are the endpoints of $T$ active relative to $U,V$, respectively.

The two unlinked images from $p$ of the inactive vertices are precisely $x_{TU},x_{TV}$, one in each of the remaining fibers. Their mate pairs are linked to each other. Their mates are active and matched, so belong to an active triangle together with a vertex $w_T$ in the fiber over $p$. There is an edge from each isolated corner to its mate. These mates cannot lie among the nineteen points, by the edge list of §1. Thus $w_T$ is on an outside line $W_T$, since the images of the four points of $U,V$ off $p$ are inside the nineteen points. The mate of $x_{TU}$ is a corner of the $W_T,T$ patch.

Consequently $v_{W_T,T}(x_{TU})\le-1$. This proves rule 1. Also $v_{W_T,U}(x_{TU})\le0$ since $x_{TU}$ sees an endpoint of $U$. The zero sum at $W_T$ requires another nonedge, proving rule 2. If $W_T=W_U$ then the second entry is at most $-1$ as well, forcing at least two more nonedges and giving rule 3. The argument is symmetric.

As an example, suppose the outside four lines form a clique in $D_p$. An outside line chosen in the assignment must be a nonneighbor of **all three** members, by rules 1 and 2. It then has degree three and cannot be chosen twice. If fewer than three of the outside lines avoid all three members, the assignment fails.

## 3. Why a line of positive excess cannot be used twice

Suppose $E_T=2$ and $T$ belongs to a triple at $p$. We show that it belongs to no other triple. At the same point this follows from the two units of deficit already used. Suppose a second triple occurs at $q\in T$, and write $T=\{p,q,r\}$.

There are just two links for $T$. Each of the fibers at $p$ and $q$ uses two link incidences, so both links must run between them. Thus the other two lines $U',V'$ in the triple at $q$ come from the matched images of $U,V$ off $p$. At both centres the endpoint $r$ of $T$ is inactive relative to both partner lines. The other endpoint is active, because that is where the two links go.

Let $y$ be the isolated corner for $U',V'$ at $q$. It is adjacent to one point of each of $U',V'$ off $q$. These are two corners in the first nineteen-point set, in the fiber over $q$. By the exchange at $U'$ and at $V'$, it also sees two distinct corners in the fiber over $r$. Indeed the exchanged vertices come from the inactive endpoint $r$ of $T$ relative to $U',V'$. Both corners are in the first set too, since the matchings preserve the set of the four active or inactive images of $U,V$ off $p$. For the inactive images the matching merely exchanges their labels.

The point $y$ is outside the first set. It differs from $q$ and sees two different points of its fiber. This excludes $T$ and all three fibers at $T$ by the mate and matching rules. The only remaining candidates in the first set are the four $U,V$ corners. They have no neighbors among the corners in the fiber over $q$. In fact the only edges to other arrays are the exchanges at $U,V$, which both go to the fiber over $r$ because $r$ is the inactive endpoint there.

Thus $y$ is an exterior point seeing weight at least four in the first configuration. This contradicts §1.

## 4. Global count

Let $N$ count triples which fail the assignment test. Each needs a line $T$ with $E_T=2$, and by §3 we can choose a different such line for every triple. At every point on any chosen $T$, both inactive vertices are in mixed pairs by §1. A positive excess involving it must therefore have directed deficits $(1,2)$ in that order. The other endpoint cannot be another chosen line.

Let $D_p^*$ be the total excess at $p$. For a line $T$ at $p$ with $a_T=2$ and $d_T\le2$, put

$$
b_p(T)=
\begin{cases}
0 &\text{if some nonneighbor has }a=0,\\
2-|\{U\in\bar N(T): a_U<4\}| &\text{otherwise}.
\end{cases}
$$

A chosen line cannot face a nonneighbor with $a=0$ since that would require a double deficit. A nonneighbor with $a<4$ must use a unit of deficit at $T$ but cannot produce positive excess there, by the [small inactive-set obstruction](README.md#2-a-local-obstruction-for-small-inactive-sets). Thus $b_p(T)$ bounds the possible contribution to $E_T$ at $p$ for a chosen line. It is nonnegative on realizable inputs.

As no positive excess is used twice,

$$
\boxed{2N\le\sum_p\min\left(D_p^*,\sum_{\substack{T\ni p\\a_T=2,\ d_T\le2}}b_p(T)\right)\le D.} \tag{23}
$$

In particular at $n=1257$, the grid counts $92,93,94$ allow at most $6,15,24$ failures respectively by [the numerical bound](patch.md). The structural argument above is independent of its coefficients.
