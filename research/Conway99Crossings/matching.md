# Line excess from the last mate pair

[中文证明](matching.zh.md) · [Line excess](excess.md) · [Grid count](interval.md)

Fix a point $p$. Label each line $i$ there by its grid degree $d_i$ and number $a_i$ of inactive vertices per fiber. On a nonedge $ij$, write $t_{ij}$ for the deficit of $i$ against $j$, the number of inactive vertices in the mate pair indexed by $j$ over $p$ on line $i$. This pair has $2-t_{ji}$ links. We have $t_{ij}+t_{ji}\ge2$ and $\sum_jt_{ij}=a_i$. We bound $\Delta_p=\sum_{i\ni p}(E_i-C_i)$.

## 1. Two matching rules

**Last pair.** Fix $i$. Each of the two matchings from the current fiber to another one must preserve the last mate pair if it preserves the other five. In particular if only two reverse deficits $t_{ji}$ can be nonzero, they must be equal. Each matching either preserves both pairs or breaks both. In general we also cannot have a single two and a single one with all other reverse deficits zero.

**Four inactive vertices.** Suppose $a_i=4$ and the current fiber contains a double inactive pair with two links. Denote its images in the other two fibers by $D_1,D_2$, both mate pairs. By the [small inactive-set lemma](README.md#2-a-local-obstruction-for-small-inactive-sets) the matching between these fibers takes $D_1$ entirely off $D_2$. Thus it exchanges each of them with the two remaining inactive vertices on the opposite side.

Let $k$ count the other fibers in which these two remaining inactive vertices are mates. There are precisely $k$ nongrid links across those fibers. No mixed pair can link across since its inactive member maps into a double pair. Active pairs have no nongrid links. By $E_i=12-2f$, where $f$ counts all nongrid links, we obtain the following bounds.

* If the two remaining inactive vertices in the current fiber are mates then $f=2+2k$. With no links at this second pair we get $E_i=8$, and with at most one link we get $E_i\ge4$.
* If they lie in two mixed pairs with $s$ links in total, then $f=2+s+k$. Only fibers with separate remaining inactive vertices can receive a mixed link. Hence $E_i\ge4$ for $s\le1$, and $E_i\ge2$ for $s=2$. When $d_i=2$ the two links cannot go to the same fiber, since two grids, a double pair and two mixed pairs would give five preserved pairs, forcing a link on the remaining active pair. Thus for $d_i=2$ the two mixed pairs always give $E_i\ge4$.

## 2. Degrees 0, 0, 3, 3, 4, 4, 4

Name the labels $O,Z,B,C,P,Q,R$ in this order. The first two are isolated. Among the last five only $BC$ is missing. Suppose $a_O=2,a_Z=3$ and $\sum a_i=25$. Then $D_p^*=1$. Both deficits on $OZ$ are positive by the small inactive-set lemma, so at least one equals one. Yet [equation (21)](patch.md) gives $v_{OZ}=v_{BC}$. The left side takes value two at an isolated corner there, and the right side is at most one at that corner, impossible.

Now suppose $a_O=0$ and $a_P=a_Q=a_R=4$. By the last-pair rule the deficits of $Z$ against $P,Q,R$ vanish. Applying the rule at $B,C$ gives

$$
x=t_{ZB}=t_{CB},\qquad y=t_{ZC}=t_{BC},\qquad
x+y=a_Z-2,\quad t_{BZ}=a_B-2-y,\quad t_{CZ}=a_C-2-x .
$$

Substitute integers between zero and two for both variables, requiring all deficits in this range and each nonedge sum at least two.

| $(a_Z,a_B,a_C)$ | $(x,y)$ | Lower bound on $\Delta_p$ |
| --- | --- | ---: |
| $(4,4,5)$ | $(1,1)$ | 4 |
| $(4,5,5)$ | $(1,1)$ | 4 |
| $(4,4,6)$ | $(2,0)$ | 14 |
| $(4,5,6)$ or $(5,4,4)$ | impossible | — |

In the first two rows the two mixed pairs at $Z$ have at most one link in total. In the third row the pairs on $ZB$ are both doubles with no links, while $Z,B$ each have a double pair with both links at $O$. Each line therefore has excess eight, and the charges are zero and two.

## 3. Degrees 0, 0, 2, 3, 3, 4, 4

Name the labels $O,Z,A,B,C,P,Q$ and take $a_A=a_B=4,a_C=6,a_P=a_Q=4$. Apart from the nonedges incident with $O,Z$ only $AB,AC$ are missing. Both cases below have $D_p^*=0$. All pairs outside grids are therefore mixed or directed from deficit two to zero.

If $(a_O,a_Z)=(0,4)$, the three pairs among $Z,A,B$ are mixed or form a directed triangle. The latter would leave $B$ with a single incoming vector, impossible by [separate cancellation](extremal.md). In the mixed case $Z,A,B$ each have a double pair with both links at $O$. By §1 their excesses are at least two, four and two. Only $B$ has a positive charge of two, giving $\Delta_p\ge6$.

If $a_O=a_Z=2$, then $OZ$ is mixed and each of $O,Z$ has one further mixed pair against $A$ or $B$. If both choose $A$, then $B$ has a single incoming vector. If both choose $B$, then the two incoming vectors at $A$ cancel, whereas (21) gives $v_{AB}+v_{AC}=v_{OZ}\ne0$. Thus they choose different labels and $AB$ is mixed as well. Now $A$ has a double pair with two links and two mixed pairs, so $\Delta_p\ge E_A\ge4$.

## 4. One isolated label and three degree-four labels

Use labels $O,T,A,C,P,Q,R$, with $(d_O,a_O)=(0,0)$ and the last three of type $(4,4)$. We use these cases.

| $(d_T,d_A,d_C)$ | $(a_T,a_A,a_C)$ | Lower bound on $\Delta_p$ |
| --- | --- | ---: |
| $(2,2,2)$ or $(1,2,3)$ | $(4,4,6)$ | 8 |
| $(2,2,2)$ | $(4,5,5)$ | 4 |
| $(1,2,3)$ | $(4,4,5),(4,5,5),(5,4,5)$ | 4 |

After removing $O$, the nonedge degrees at $T,A,C$ sum to nine, while $P,Q,R$ have one each. Therefore $T,A,C$ are pairwise nonadjacent and the three other nonedges cross between the two groups. By the last-pair rule the deficits from $T,A,C$ towards the degree-four lines vanish. Each spends two units at $O$ and all remaining units on the triangle.

In row one put $x=t_{TC},y=t_{AC}$. Since $TA$ needs at least two units, $x+y\le2$. The line $C$ spends two units on each of $T,A$. If $x+y=1$ then at $C$ the nonzero reverse deficits are a one and possibly a two, violating the last-pair rule. If $x=y=0$, both deficits on $TA$ are two. If either $x$ or $y$ equals two then the corresponding pair has both deficits two. In either case a line with $a=4$ contributes eight by §1. If $x=y=1$ then $T,A$ each have two mixed pairs with at most one link in total, so each contributes at least four.

In row two each of $A,C$ spends three units on the triangle, hence at least one on $T$. If the two remaining units at $T$ go to one pair, this pair has at most one link. Otherwise $T$ has two mixed pairs and $d_T=2$. Both give $E_T\ge4$.

In row three the reverse deficits at $C$ satisfy $t_{TC}=t_{AC}$. They cannot both vanish, since $C$ has only three units left on the triangle. They cannot both equal two, since the two deficits on $TA$ would then sum to at most one. Thus both equal one. If $a_A=4$ then $A$ has two mixed pairs and contributes at least four. Otherwise $a_T=4,a_A=5$ and $t_{AT}=2$. The mixed pairs at $T$ have at most one link in total, again giving at least four.
