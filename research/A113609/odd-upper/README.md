# A113609 的奇数上指数

写 $p^a+2=r^b$，其中 $p,r$ 为质数，$a,b\ge2$。设 $W=8(2^{64}-1)$，本篇研究 $p\equiv-1\pmod W$。上次对 $p$ 在模 $7,13,241,97,673$ 下指定了一组余数。这次得到的定理适用于这五个模数下**任意一组可逆余数**。每组中都有一条更细的等差数列，其中每个质数都不能作为较小数 $p^a$ 的质底数。这些子数列之外的 $p$ 仍待判定。[原题](https://lefttosolve.com/p/OeisA113609.conjecture) · [上次的五模数结果](../minus-one/README.md) · [每个余数类中的排除定理](OddExclusion.lean)

## 整个目标类中的上底数

$W$ 已保证 $p>25$，所以假设的解必有 $a$ 为奇数。于是 $r^b\equiv1\pmod W$。若 $b$ 为奇数，则无论其他模数下的余数如何，都有
$r\equiv1\pmod{8(2^{32}-1)},\qquad 8(2^{32}-1)=34359738360.$
该同余来自一个乘法阶计算。该模数的欧拉函数为 $2^{33}$。$r$ 的乘法阶同时整除这个 2 的幂与奇数 $b$，故只能为 1。进一步，由 $\varphi(W)=2^{47}\cdot3\cdot5\cdot17449$ 可知，若 $3,5,17449$ 均不整除 $b$，则 $r\equiv1\pmod W$。这两条结论不使用文献的高度界。[Lean 中的 upper_base_residue 和 upper_base_or_exponent](OddCover.lean)

## 七个新模数如何限制两个指数

取 $Q=56308742593741$、$A=5917965076835$。$Q$ 是下表七个质数的乘积，与 $W$ 及此前五个辅助质数都互素。$A$ 由最后一列用中国剩余定理得到。

| 辅助质数 $q$ | 指数余数条件 | $A\bmod q$ |
| ---: | --- | ---: |
| 11 | $j\equiv1\pmod5$ | 9 |
| 31 | $j\equiv7\pmod{10}$ | 23 |
| 41 | $j\equiv13\pmod{20}$ | 5 |
| 61 | $j\equiv23\pmod{60}$ | 44 |
| 1321 | $j\equiv43\pmod{60}$ | 1193 |
| 151 | $j\equiv19\pmod{30}$ | 135 |
| 331 | $j\equiv14\pmod{15}$ | 165 |

构造时枚举 $2^{60}-1$ 的质因数，去掉 $W$ 和旧五个模数中的质数，对剩下的 $q$ 计算 $-2$ 的乘法阶 $d$。对模 $d$ 可逆的目标余数 $j$，取 $A\equiv(-2)^{j^{-1}\bmod d}\pmod q$。这样 $q\mid A^j+2$。模 60 的 16 个可逆余数各自恰好命中表中一行。该表的两个方向分别限制 $a$ 和 $b$。[同余证书与整数复核](check_certificate.py)

- **限制 $a$。** 若 $p\equiv A\pmod Q$，且 $3,5$ 都不整除奇数 $a$，则某一行迫使 $q\mid p^a+2=r^b$。只能有 $r=q$，而七个 $q$ 均不余 $1\pmod{17}$，与上节结论矛盾。因此奇数 $b$ 的任何解均满足 $3\mid a$ 或 $5\mid a$。[three_or_five](OddCover.lean)
- **限制 $b$。** 若 $r\equiv-A\pmod Q$、$p>1321$，则奇数 $b$ 必须满足 $3\mid b$ 或 $5\mid b$。否则某一行给出 $A^b\equiv-2\pmod q$，而 $r^b\equiv-A^b\equiv2\pmod q$，迫使 $q\mid p^a$。这与 $p$ 为大于表内每个 $q$ 的质数矛盾。此方向对 $p\bmod Q$ 没有要求。[upper_three_or_five](UpperSide.lean)

第二个方向直接给出一族完全由 Lean 证明的**底数对**排除。如果 3 和 5 在 $p+1$ 中各只出现一次，前稿的素数平方判据就同时禁止 $3\mid b$ 和 $5\mid b$。因此每个这样的 $p>1321$ 都不能与任何 $r\equiv-A\pmod Q$ 配成奇数上指数的解。即使较小质底数在新旧十二个小模数下都余 $-1$，仍有无穷多这样的配对。具体取 $L=W\cdot7\cdot13\cdot241\cdot97\cdot673$、$D=LQ$，令 $p\equiv D-1\pmod{15D}$，并令 $r\equiv1\pmod L,\ r\equiv-A\pmod Q$。两个底数都可以任意大。这个结论排除指定的配对，其他 $r$ 仍须检验。[配对排除与狄利克雷定理的 Lean 证明](UpperSide.lean) · [素数平方判据](../minus-one/AdaptivePell.lean)

## 每个旧余数类里都有整条子数列无解

仅用上表的七个余数，奇数 $b$ 的候选就已归到两个固定方程。取 $d=3$ 或 $5$ 使 $d\mid a$，设 $X=p^{a/d}$，则 $X^d+2=r^b$。Bérczes、Evertse 和 Győry 的定理 2.3 取 $K=\mathbb Q$、$S=\{\infty\}$、$f(T)=T^d+2$，给出
$$b\le (10d^2)^{40d}2^{11d}\le E,\qquad E=250^{200}2^{55}.$$
多项式没有重根，论文的 $\widehat h=\log2$，且 $r>1$。若同时用定理 2.1，则 $\log p\le\log X\le30^{1750E^3}2^{1000E^2}$，故七个小模数指定的数列里至多有有限个较小质底数能给出奇数上指数的解。下面的整条子数列排除只用**指数上界** $b\le E$。[论文定理 2.1、2.3](https://arxiv.org/pdf/1301.7168#page=4) · [两条估计在本题的应用](OddCover.lean)

固定旧五个模数下任意一组可逆余数，保留 $p\equiv-1\pmod W$，再加上 $p\equiv A\pmod Q$。这些条件相容。要让数列中的质数统一无解，只须把 $b$ 的每个可能质因子逐一挡住。

1. 令 $s=151684413632958027135620963313488665776172231$。这个辅助质数等于 $51\operatorname{rad}(LQ)+1$，其中 $\operatorname{rad}$ 表示不同质因子的积。取 $p\equiv1\pmod{s^2}$，于是 $r^b\equiv3\pmod{s^2}$。设 $N=LQs^2$、$\Phi=s(s-1)$。$N$ 的 21 个不同质因子 $\ell$ 都满足 $\ell\mid\Phi$ 且 $3^{\Phi/\ell}\not\equiv1\pmod{s^2}$。若 $\ell\mid b$，欧拉定理却给出 $3^{\Phi/\ell}\equiv(r^{b/\ell})^\Phi\equiv1\pmod{s^2}$。故 $\gcd(b,N)=1$，也排除了所有偶数 $b$。Lean 用底数 3 的 Lucas 证书证明了 $s$ 的素性，并核验了 21 项同余。[辅助质数与模平方检验](OddExclusion.lean)
2. 对每个 $\ell\le E$、$\ell\nmid N$ 的质数，再取 $p\equiv\ell-1\pmod{\ell^2}$。此时 $\ell\mid p+1$ 且 $\ell^2\nmid p+1$，由素数平方判据有 $\ell\nmid b$。新增的模数两两互素，且都与 $N$ 互素，每个指定余数也与其模数互素。[对任意有限上限的 Lean 构造](PrimeSquareProgression.lean)
3. 中国剩余定理给出模 $N\prod_{\ell\le E,\ \ell\ \mathrm{prime},\ \ell\nmid N}\ell^2$ 的一个可逆余数。该数列中的每个质数都被排除，因为 $2\le b\le E$ 至少要有一个不超过 $E$ 的质因子。由狄利克雷定理，这样的质数有任意大的。五个旧模数共有 $\varphi(7\cdot13\cdot241\cdot97\cdot673)=1\,114\,767\,360$ 组可逆余数，以上构造适用于每一组。[excluded_each_class 与 unbounded_old_tuple](OddExclusion.lean)

$E$ 本身有 497 位。完整模数以精确的有限乘积表示，未展开为十进制数字。这一结论给每组旧余数构造一条无解子数列，整组中的其他质数仍未判定。

## 一个能直接检验的质数

把上面的有限筛取在 100，对于不整除 $N$ 的质数，只须另加 $19,23,29,37,43,47,53,59,67,71,73,79,83,89$ 的平方模数。选择一个在 $L$ 下余 $-1$、在 $Q$ 下余 $A$、在 $s^3$ 下余 1 且满足这 14 项同余的 225 位整数 $P$。$P$ 的完整数值和乘法阶证书保存在 Lean 文件中。每个 $P$ 的质因子 $q$ 上都有一个阶恰为 $s^3$ 的元素，所以 $s^3\mid q-1$。由 $P<s^6$ 可知 $P$ 为质数。[具体数值、素性和指数证明](ConcretePrime.lean)

对这个 $P$，Lean 无须文献估计即可证明，任何候选必须同时满足 $3\mid a$ 或 $5\mid a$，且 $b$ 的**每个**质因子都超过 100。这尚未排除该 $P$ 的所有指数。这个实例和上一节使用 497 位上限的无穷子族是两个不同的结论。[重建与复核程序](check_certificate.py)

## 复现与证明范围

沿用前稿的 Lean 4.33.1、mathlib 提交 **0df444a360eaa60ab8c11dca51a86af692955474** 和 **objects**、**LEAN_PATH**。先按前稿命令编译到 **AdaptivePell** 和 **FiveModuli**，再运行以下命令。[依赖设置](../minus-one/README.md#lean-验证与复现)

~~~sh
set -e
for m in OddCover PrimeSquareProgression OddExclusion UpperSide ConcretePrime; do
  lean -j1 --root="$notes/odd-upper" -o "$objects/$m.olean" "$notes/odd-upper/$m.lean"
  leanchecker --verbose "$m"
done
python3 -B "$notes/odd-upper/check_certificate.py"
~~~

上底数同余、双向覆盖、底数对排除、任意有限上限的筛、具体质数的证书，以及从文献估计到无穷排除的推论都有 Lean 证明。论文的指数界和高度界分别写成显式假设。整条子数列的定理只接收指数界。[编译、内核重放和公理依赖记录](verification.txt)

余下的一个具体情形是 $p\equiv-1,\ r\equiv1\pmod{LQ}$。此时对每个奇数指数，本表中的七个质数在两个方向上都无法强迫出新的质因子。下一步可利用实际 $p$ 或 $r$ 的因子来选辅助模数，尤其是 $b$ 与 $3\cdot5\cdot17449$ 互素时，上底数必须满足整个模 $W$ 的限制。

续稿取 $g=\gcd(p+1,r-1)$，在模 $g^2$ 下保留指数信息，并检验 $r-1$ 各质因数上的平方剩余。由此得到了两种大小下界、一个密度结论和最小下质底数的完整奇指数排除。[同时余负一和正一的情形](../mirror/README.md)
