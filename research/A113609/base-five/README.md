# A113609 双奇指数情形下的底数 5

设 $r$ 是异于 5 的奇质数，$a,b$ 是至少为 3 的奇数。则 $5^a$ 和 $r^b$ 不可能相差 2。等价地，对佩尔方程 $x^2-5ry^2=1$ 的每个正整数解，只要 $y$ 是 $5r$ 的奇数倍，就有质数 $q\mid y$，其中 $q\ne5,r$。这也适用于满足该条件的最小正解。上次留下的八个模 600 余数类因而全部排除。这里两个指数都必须是奇数，例如已知的 $5^2+2=3^3$ 有一个偶指数。[前次笔记](../third-prime/README.md) · [本次主定理](FiveExclusion.lean)

## 为什么余 583 的整类都能排除

先证明一个降幂引理。若 $r>5$ 为质数，$X$ 为整数，$j\ge0$，则

$$
5X^2+2=r^{2j+1}\quad\Longrightarrow\quad r=5s^2+2\quad\text{对某个整数 }s.
$$

这说明 $r\equiv2\pmod5$。上次的八类中，$103,223,463,583$ 模 5 都余 3，所以这四类连 $5X^2+2=r^{2j+1}$ 都无解。特别地，余 583 的结论对任意整数 $X$ 都成立。[降幂证明](FiveRepresentation.lean) · [模 5 与模 600 的推论](FiveExclusion.lean)

降幂引理用到两个事实。

1. $r$ 有表示 $r=5s^2+2t^2$。从二次型 $r u^2+2(5X)uv+5r^{2j}v^2$ 出发。它在 $(1,0)$ 取值 $r$，系数满足 $ac-h^2=10$，其中 $2h$ 是交叉项系数。用整变量替换使 $|2h|\le a$。若 $a\ge4$，则新的末项系数 $c=(h^2+10)/a<a$，对换首末项即可继续下降。只剩 $u^2+10v^2$ 和 $2u^2+5v^2$ 两种形式。第一种会使 $r$ 以及 $r^{2j+1}$ 模 5 都是平方，但 $5X^2+2\equiv2\pmod5$，故只剩第二种。
2. 这个表示中的 $t$ 必为 $\pm1$。令 $N=r^{2j+1}$。展开 $(s\sqrt5+t\sqrt{-2})^{2j+1}=U\sqrt5+V\sqrt{-2}$，得到 $5U^2+2V^2=N$。两个系数的整数递推给出 $t\mid V$ 且 $r\nmid V$。由两种表示相减得 $5(U-XV)(U+XV)=N(1-V^2)$。因 $r\nmid 2\cdot5XV$，两个因子 $U-XV,U+XV$ 不能同时被 $r$ 整除，所以其中一个被整个 $N$ 整除。恒等式 $(5XU\pm2V)^2+10(U\mp XV)^2=N^2$ 又给出 $|U\mp XV|<N$。那个因子只能为零，代回得到 $V^2=1$，再由 $t\mid V$ 得证。Lean 用整数递推核验这一步。[二次型约化、递推与大小估计](FiveRepresentation.lean)

## 其余四类怎样排除

若 $5^a+2=r^b$，取 $X=5^{(a-1)/2}$。引理给出 $r=5s^2+2$，所以

$$
(r-1)^2-5r\,s^2=1,\qquad 0<|s|<r.
$$

于是 $(r-1,|s|)$ 是一个具体的佩尔正解。前次已证，同一幂差若存在，**每个**佩尔正解的第二坐标都被 $5r$ 整除。将它用在这个解上便得到矛盾。剩下的 $127,247,367,487$ 四类也由此排除。反向等式 $r^b+2=5^a$ 模 3 给出 $3\mid r$。对于 $r=3$，前次的孪生质数定理已排除双向幂差。[佩尔整除定理](../OddPowerGap.lean) · [两种方向及第三个质因数的证明](FiveExclusion.lean)

## 交换底数的判据能走多远

上次取 $M=r$ 和 $t=(r-1)/3$。如果 $5^t\equiv1$ 而 $4^t\not\equiv1\pmod r$，就不能有 $5^a\equiv\pm2\pmod r$。八个余数类各有一个小的质数例子。表中最后一列使用各行的模数 $r$，八行的 $5^t\bmod r$ 都是 1。

| $r\bmod600$ | $r$ | $t$ | $4^t\bmod r$ |
| ---: | ---: | ---: | ---: |
| 103 | 1303 | 434 | 95 |
| 127 | 3727 | 1242 | 2538 |
| 223 | 823 | 274 | 174 |
| 247 | 1447 | 482 | 704 |
| 367 | 367 | 122 | 83 |
| 463 | 1063 | 354 | 719 |
| 487 | 487 | 162 | 254 |
| 583 | 4783 | 1594 | 3037 |

**每一类都有无穷多个能由这个判据直接排除的质数。** 取 $K=\mathbb Q(\zeta_{600},\sqrt[3]{5},\sqrt[3]{4})$。这是伽罗瓦扩张，只有 $2,3,5$ 可能分歧。对表中任意一行，取和该行质数有相同弗罗贝尼乌斯共轭类的质数。切博塔廖夫密度定理保证这样的质数有正密度。它们在分圆子域上的作用相同，故模 600 余数相同。在 $T^3-5$ 和 $T^3-4$ 的根上的置换有相同的循环类型，故两个多项式分别保持原有的分解类型。因为这些质数都模 3 余 1，$u$ 是非零立方剩余当且仅当 $u^{(r-1)/3}=1$。所以这些质数上 5 都是立方剩余，4 都不是，原判据逐一适用。这项无穷性使用文献定理。Lean 核验了各行素性、余数类、两项模幂条件以及它们对佩尔解的推论。[Lean 证书](SwappedTest.lean) · [Lenstra 对切博塔廖夫定理及多项式分解类型的说明](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf)

**这个判据也会漏过同一类的质数。** 对 $r=2383\equiv583\pmod{600}$，Lean 核验了
$$
5^{4\,625\,356\,335}\equiv-2\pmod{2383^3}.
$$
平方后 $4$ 本身就是 5 的一个幂。对每个 $M\mid2383^3$ 和每个 $t\ge0$，只要 $5^t\equiv1\pmod M$，就有 $4^t\equiv1\pmod M$。因此原判据在这个质数上找不到见证。上面的降幂引理仍然排除了 $r=2383$。[全部模数和指数的 Lean 证明](SwappedTest.lean)

## 与已有工作的关系

Vandita Patel 在 2021 年在线发表的论文中分类了若干互素情形的 $C_1X^2+C_2=Y^n$，其中 $n\ge3$。第 7 节涵盖 $(C_1,C_2)=(5,2)$，解表中没有这一对。我们的应用满足互素条件，因为 $X$ 是 5 的幂，而 $r$ 是异于 5 的奇质数。因而正向幂差的排除已是这项分类的推论。本笔记给出只针对底数 5 的另一条证明，Lean 从整数运算和前次的佩尔定理推出结论。它还说明了原模幂判据的适用范围。[Patel 论文，第 7 节及解表](https://research.manchester.ac.uk/files/199221203/Patel2021_Article_ALucasLehmerApproachToGenerali.pdf)

## 复核

环境为 Lean 4.33.1 和 mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`。主定理 `third_for_base_five` 对所有异于 5 的奇质数成立。`unbounded_in_eight` 另调用 mathlib 的狄利克雷定理，证明对八类中每一类和任意大小界，都能找到更大的质数适用这个主定理。这个 Lean 无穷性结论与上面关于**原模幂判据**的切博塔廖夫论证有不同的断言。

本次从空的对象目录重编了下列七个模块，三个新模块也都经过 `leanchecker` 内核回放。对十三个公开定理执行 `#print axioms`，其中 `cubic_residues` 没有公理依赖，其余十二个只使用 `propext`、`Classical.choice`、`Quot.sound`。

在已取得构建缓存的上述 mathlib 项目根目录运行以下命令。`notes` 指向本笔记的上一级 A113609 目录。

```sh
set -e
notes=/absolute/path/to/A113609
objects=$(mktemp -d)
export LEAN_PATH="$objects:$(lake env printenv LEAN_PATH)"
build() {
  lean --root="$1" -o "$objects/$2.olean" "$1/$2.lean"
}
build "$notes" GapTwo
build "$notes" OddPowerGap
build "$notes/pell-followup" PellCandidates
build "$notes/third-prime" ThirdPrime
for m in FiveRepresentation FiveExclusion SwappedTest; do
  build "$notes/base-five" "$m"
done
for m in FiveRepresentation FiveExclusion SwappedTest; do
  leanchecker --verbose "$m"
done
```
