# A113609 中乘法阶恰为 5 的大商分支

设 $p,r\ge100$ 为质数，$a,b\ge2$，并且 $p+1=(r-1)t$。若 $t\ge10^{28}$ 且 $r$ 模 $p+1$ 的乘法阶恰好是 5，则
$$
p^a+2\ne r^b.
$$
这覆盖了题设的 $t>25\cdot10^{36}$，对 $b$ 的奇偶性均适用。在前稿的两个余数类中，只要 $r-1\mid p+1$，前稿的商下界就会自动把任何假想解带入上述范围。结合上次对阶 3 的排除，奇数 $b$ 的剩余解必须具有至少为 7 的奇数阶。[完整分支的 Lean 定理](FifthOrder.lean) · [前稿的商下界](../mirror/MirrorBases.lean) · [阶为 3 的前稿](../quotient/README.md) · [原题](https://lefttosolve.com/p/OeisA113609.conjecture)

## 模平方候选与类数

设 $m=p+1$，假设有解。前稿证明 $a$ 为奇数。把原方程模 $m$ 化简，得 $r^b\equiv1\pmod m$，所以可写 $b=5k$，$k\ge1$。又有 $r^5=1+mC$，其中 $C$ 是非负整数。模 $m^2$ 的同余给出 $a\equiv kC\pmod m$。在已知指数界内，每个固定底数对至多留下一组互素的 $(a,k)$。类数条件 $10k\mid H$，其中 $H=h(-8p)$，进一步要求 $10\mid H$ 且 $k\mid H/10$。[模平方提升与唯一性](../quotient/OrderLift.lean) · [类数整除的来源](../general-gap/README.md)

再提升一次，能够检验这个候选而不必计算具体类数。下面先用整数运算证明任何假想解都满足
$$
t\le 66b^4=41250k^4.
$$
因此在 $t>25\cdot10^{36}$ 范围内，候选还须满足 $k\ge156902194$。这个数来自 $41250\,(156902193)^4\le25\cdot10^{36}<41250\,(156902194)^4$。对于已知类数的底数，只有 $H/10$ 的约数中达到这个下界的数才需保留。[与类数合用的 Lean 判据](FifthOrder.lean)

## 模立方给出一个正倍数

反设 $66b^4<t$。由于 $r\le p$，有 $a<b<t\le m$。于是 $a$ 正好是 $kC$ 模 $m$ 的最小非负余数，可以写
$$
kC=a+mn,\qquad n\ge0.
$$
将 $p^a+2=2-(1-m)^a$ 和 $r^b=(1+mC)^k$ 展开到二次项，在模 $m^3$ 下比较，得到
$$
m\mid 2n+k(k-1)C^2+a(a-1).
$$
乘以 $k$，再用 $kC\equiv a\pmod m$，可得
$$
m\mid T,\qquad T=2kn+(k-1)a^2+ka(a-1).
$$
整个推导只乘以 2 和 $k$，对偶数模数 $m$ 也有效。因 $a\ge2$、$k\ge1$，最后一项严格为正，所以 $T>0$。Lean 中的这一引理只要求原式在模 $m^3$ 下同余。[模立方的整数证明](CubicLift.lean)

令 $g=r-1$。前稿给出 $g^2\le\max\{am,bg\}$。因 $a<b$、$g\le m$，有 $g^2\le bm=bgt$，即 $g\le bt$。再用 $r\le2g$ 及 $k\le b$，得到
$$
n m^2\le k(r^5-1)\le b(2g)^5
=32b g^3 g^2\le32b^3g^3t^2=32b^3g m^2.
$$
于是 $n\le32b^3g$。$T$ 的第一项至多为 $64b^4g$，另两项各至多为 $b^3\le b^4g$。因此
$$
0<T\le66b^4g<tg=m.
$$
这与 $m\mid T$ 矛盾，故 $t\le66b^4$。这一步只需 $t\ge3$、$a$ 为奇数和五次幂模 $m$ 余 1，以及前稿已证明的整数不等式。[共同因数的整数不等式](../mirror/MirrorArithmetic.lean) · [商的四次幂上界](FifthOrder.lean)

## 排除全部指数

前稿根据 Bennett、Bugeaud、Mignotte 的定理 4 推出 $b<7563\log t$，其中 $\log$ 是自然对数。对所有 $t\ge10^{28}$，另有
$$
66(7563\log t)^4<t.
$$
为验证这个数值界，取 $u=\sqrt[4]{t}\ge10^7$，用 $\log y\le y-1$ 于 $y=u/10^7\ge1$，可得 $130000\log u<u$。于是 $4(7563\log t)=121008\log u<u$，取四次方即可。两条上界合在一起给出 $66b^4<t$，与整数部分的必要条件冲突。所有可能的 $k$ 都被排除，包括通过 $10k\mid H$ 的候选。[原论文定理 4](https://irma.math.unistra.fr/~bugeaud/travaux/BBMshortDEF.pdf#page=4) · [前稿的指数界](../quotient/QuotientSize.lean) · [四次幂与对数的 Lean 比较](QuinticSize.lean)

## $b=5$ 的独立短证

在前稿的共同余数类里，$3\mid r-1$。若 $t\ge3$ 且 $p^a+2=r^5$，则 $a<5$。又因 $a\ge2$ 为奇数，只有 $a=3$。写 $v_3(x)$ 为 3 在 $x$ 中的指数。升幂引理给出
$$
v_3(r^5-1)=v_3(r-1),\qquad
v_3(p^3+1)=v_3(p+1)+1\ge v_3(r-1)+1.
$$
原方程要求这两个整数相等，矛盾。因此这一特例在 $t\ge3$ 时就已排除，也无须假设 $r$ 的乘法阶恰为 5。[独立 Lean 定理 no_b_five](FifthOrder.lean) · [一般的赋值引理](../quotient/QuotientLocal.lean)

## 复核

沿用前稿的 Lean 4.33.1、mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474` 及 formal-conjectures 提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。完整分支的 Lean 定理沿用前稿的 `PaperTwoLogs`，其内容是上述已发表的定理 4 在大质底数上的特例。这项文献输入在定理的参数中明列。模立方整除、$t\le66b^4$、类数候选的数值下界和 $b=5$ 的短证均不需要这一输入。[输入的精确定义](../mirror/TwoLogs.lean)

先按[前稿复核说明](../quotient/README.md)编译其依赖。在同一环境中运行以下命令，`notes` 指向 A113609 目录，`objects` 指向已加入 `LEAN_PATH` 的对象目录。

```sh
set -e
for m in CubicLift QuinticSize FifthOrder; do
  lean -j1 --root="$notes/order-five" -o "$objects/$m.olean" "$notes/order-five/$m.lean"
  leanchecker --verbose "$m"
done
```

[编译、内核重放和公理依赖记录](verification.txt)

后续在 $t\ge10^{37}$ 时又排除了阶恰为 7 的情形。[阶为 7 的商界与证明](../order-seven/README.md)
