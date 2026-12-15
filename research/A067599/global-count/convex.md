# 把计数指数从 5/9 降到 9/17：把数字串看成格多面体

对[前一份推导](proof.md)里的同一个问题，现在有更强的无条件上界：
$F_b(X)=O_b(X^{9/17})$。和只沿一个方向平移相比，这里利用了所有解都在同一凸包的顶点上。顶点数由一个已有的几何定理控制。新的最坏情况从最后剩三块移到了最后剩五块。这个“最坏”是上界方法的瓶颈，不表示这样的解真的存在。

## 1. Setup

Keep the definitions and the block estimates of [the elementary
argument](proof.md). We prove, for every fixed integer base $b\ge2$,
$$
 \#\{2\le n\le X:E_b(n)=n\}\ \ll_b\ X^{9/17}.
$$

Use the same crossing at $D/2$, now calling the crossing block short
if $h\le D/40$. The short-block argument gives
$b^{21D/40+o(D)}=o(b^{9D/17})$. Otherwise all $t<40$ remaining
blocks, starting with the crossing block, have exponent one for
sufficiently large $D$. For $t=1$ use the earlier $O_b(b^{D/2})$
bound. Suppose $t\ge2$.

Fix the preceding width $w<D/2$ and all remaining block lengths
$h=h_1\le\cdots\le h_t$ with $w+h\ge D/2$ and $\sum_i h_i=D-w$.
As before
$$
 b^{w+t-1}<m<b^{w+2t},\qquad P_i=b^{h_i-1},\qquad
 P_i/b\le p_i<P_i ,
$$
where $m$ is the prefix product. We retain the first count
$O_b(b^{w+h})$ from (2) of the elementary note. We will replace
its second count by
$$
 O_b\!\left(b^{w+(D-2w)(t-1)/(t+1)}\right).                \tag{1}
$$

## 2. Every solution is a vertex

Fix $m$, and hence its uniquely determined prefix code. The possible
prime vectors satisfy the equation from the earlier (3),
$$
 m\prod_i p_i=A+\sum_i C_i p_i,\qquad
 C_i=b^{1+\sum_{j>i}h_j},\qquad A>0.                     \tag{2}
$$
On the positive orthant define
$$
 f(x)=\log m+\sum_i\log x_i-\log(A+\sum_i C_i x_i).
$$
This function is **strictly concave**. For every nonzero direction $v$,
$$
 D_v^2 f(x)
 =-\sum_i(v_i/x_i)^2+
 \frac{(\sum_i C_i v_i)^2}{(A+\sum_i C_i x_i)^2}<0,
$$
by Cauchy–Schwarz and
$\sum_i(C_i x_i)^2<(A+\sum_i C_i x_i)^2$.
Consequently no solution of $f(x)=0$ can be a nontrivial convex
combination of distinct other solutions. All the solution vectors,
if any, are vertices of their convex hull $K$.

## 3. Relative lattice volume, including deficient rank

Suppose $K$ is nonempty, let $r$ be its affine dimension, and translate
a solution to the origin. The translated hull lies in the $r$-space
$W=\operatorname{span}(K-K)$. Differences of solutions belong to
$$
 \Lambda=\{z\in W\cap\mathbb Z^t:\ \sum_i C_i z_i\equiv0\bmod m\}.
$$
It is a full lattice in $W$: it is discrete and contains a spanning
set of differences. Translate back or use the translated hull; the
difference body and the relative volume are the same.

The volume of $K$ in units of a fundamental cell of $\Lambda$ satisfies
$$
 \operatorname{vol}_{\Lambda} K\ \le\
 \#((K-K)\cap\Lambda) \ \ll_b\ b^{D-2w}.                  \tag{3}
$$
For the first inequality average the number of points of a translate
of $\Lambda$ in $K$ (after the above translation of $K$ into $W$).
Integrating the counting function over one fundamental cell and
unfolding gives mean $\operatorname{vol}_{\Lambda} K$. From a translate
attaining at least this mean, subtract one of its points in $K$ from
all the others, including itself. The resulting distinct points belong
to the difference body and the lattice.

For the second inequality, $|z_i|<P_i$ for every such difference.
The integer map $z\mapsto\sum_i C_i z_i$ is injective in this entire
box. Indeed, if two vectors have equal image, divide by $C_t$ and
reduce modulo $b^{h_t}$. The last coordinates differ by less than
$2P_t\le b^{h_t}$, hence are equal. Continue backwards. The image
lies in an interval of length at most $2\sum_i C_iP_i=O_b(b^{D-w})$.
Counting multiples of $m$ proves (3); no assumption that the solution
vectors span $\mathbb R^t$ has entered.

Use the **lattice-polytope vertex bound of Andrews**, in the form
stated for $k=0$ in [Bárány and Larman, Theorem 2, p. 168](https://www.renyi.hu/~barany/cikkek/73.pdf#page=2);
see also [Andrews (1963)](https://doi.org/10.1090/S0002-9947-1963-0143105-7).
An $r$-dimensional lattice polytope of positive volume $V$ in
$\mathbb R^r$ has $O_r(V^{(r-1)/(r+1)})$ vertices for $r\ge2$.
To apply this, take coordinates in a basis of $\Lambda$; the
translated polytope is then full-dimensional with integer vertices
and its ordinary volume is the left side of (3).

For $r=0,1$ there are at most two vertices. For $r\ge2$ the exponent
$(r-1)/(r+1)$ increases with $r$, which is at most $t$. Thus in all
cases we get
$$
 O_b\!\left(b^{(D-2w)(t-1)/(t+1)}\right)
$$
solutions per $m$. The number of possible $m$ is $O_b(b^w)$,
proving (1). The constants in the dimension-dependent theorem are
harmless here since $t<40$.

## 4. Optimizing the cut

The exponents of the two counts are bounded by
$$
 \frac{D+(t-1)w}{t}
 \quad\text{and}\quad
 \frac{(t-1)D-(t-3)w}{t+1}.
$$
For $t=2$ the second is $(D+w)/3\le D/2$. For $t\ge3$ the first is
increasing in $w$, the second nonincreasing. Their intersection is at
$$
 w=\frac{t^2-2t-1}{2t^2-3t-1}D.
$$
Their minimum is therefore at most
$$
 \frac{t^2-t-2}{2t^2-3t-1}D
 =\left(\frac9{17}-\frac{(t-5)^2}{17(2t^2-3t-1)}\right)D.
$$
Except for $t=5$ the strict gap absorbs the polynomial number of
width choices.

For $t=5$ set $\Delta=w-7D/17$ and $\eta=(D-w)/5-h\ge0$.
The exponents at the actual $w,h$ are
$$
 9D/17+4\Delta/5-\eta,\qquad 9D/17-\Delta/3 .
$$
Their minimum is at most $9D/17-(|\Delta|+\eta)/8$: take the first
for negative $\Delta$, otherwise one sixth of the first plus five
sixths of the second. For fixed $w,h$, there are at most
$(1+5\eta)^3$ choices for the other four lengths since their
excesses over $h$ sum to $5\eta$. Sum
$(1+5\eta)^3 b^{-(|\Delta|+\eta)/8}$
over $\Delta\in\frac1{17}\mathbb Z$, $\eta\in\frac15\mathbb Z_{\ge0}$.
This converges independently of $D$. Summing the resulting
$O_b(b^{9D/17})$ over the digit strata gives the theorem.

In particular, for each $\sigma>9/17$ the sum of $n^{-\sigma}$ over
fixed points $n>Y$ is $O_{b,\sigma}(Y^{9/17-\sigma})$.
This is a counting estimate, not a construction or a proof of
nonexistence. The [small arithmetic checks](check_convex.py) cover
only finite instances of the inequalities. The proof uses a published
geometric theorem, not these computations. No priority or independent
peer-review claim is made.
