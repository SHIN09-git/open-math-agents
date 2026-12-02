# A113609 中乘法阶恰为 7 的大商分支

设 $p,r\ge100$ 为质数，$a,b\ge2$，且 $p+1=(r-1)t$。若 $t\ge10^{37}$ 且 $r$ 模 $p+1$ 的乘法阶恰为 7，则 $p^a+2\ne r^b$。这覆盖了前稿的 $t>2.5\times10^{37}$，对 $b$ 的两种奇偶性都成立。结合已排除的阶，在这个范围内，奇数 $b$ 的任何解都必须使乘法阶至少为 9。[完整分支的 Lean 定理](SeventhOrder.lean) · [阶 5 的前稿](../order-five/README.md) · [原题](https://lefttosolve.com/p/OeisA113609.conjecture)

## 商的六次幂上界

记 $m=p+1$、$g=r-1$，所以 $m=gt$。反设方程有解。前稿保证 $a$ 为奇数。模 $m$ 化简原方程，有 $r^b\equiv1\pmod m$，故 $b=7k$，$k\ge1$。写 $x=r^7-1=mC>0$，则
$$
(1+x)^k=2-(1-m)^a.
$$
只要 $t\ge3$，就有 $p\ge r$ 和 $a<b$。前稿的整数不等式 $g^2\le\max\{am,bg\}$ 因而给出 $g\le bt$。[幂同余](../mirror/MirrorOrders.lean) · [公因数的整数不等式](../mirror/MirrorArithmetic.lean)

以下证明任何这样的解都满足
$$
\boxed{t\le128b^6}.
$$
这一步只用到整数运算。反设 $t>128b^6$，先用模 $m^4$ 将原方程化为一个整数等式，再用下一项系数检验这个等式。[商界的 Lean 证明](SeventhOrder.lean)

### 模四次方迫使三次多项式精确相等

令
$$
\begin{aligned}
A&=ka(a-1)+(k-1)a^2,\\
B&=k^2a(a-1)(a-2)+3k(k-1)a^2(a-1)+(k-1)(2k-1)a^3,\\
P(m)&=6k^2am-3kA m^2+B m^3.
\end{aligned}
$$
对 $(1+x)^k=2-(1-m)^a$ 作二项展开，清除分母后得到
$$
m^4\mid E,\qquad E=36k^3x-6P(m).
$$
系数可由形式幂级数 $(2-(1-m)^a)^{1/k}-1$ 读出。Lean 的推导直接在交换环中展开整数次幂，并保留清除分母时的因子，因而适用于偶数 $m$ 以及 $k$ 与 $m$ 不互素的情形。[整数系数的展开](SepticTaylor.lean) · [整除引理](SepticDivisibility.lean)

由 $x\le(2g)^7$、$g\le bt$、$b=7k$ 得 $36k^3x\le14b^6g m^3$。又有 $0\le A\le2ka^2$、$0\le B\le6k^2a^3$，因此 $6P(m)$ 的三项绝对值各至多为 $36b^5m^3$。合并得
$$
|E|\le122b^6g m^3<128b^6g m^3<t g m^3=m^4.
$$
于是 $E=0$。由于 $E$ 有正有负的项，这个等号需要单独处理。[绝对值估计](SepticBounds.lean)

### 模五次方排除等号

四次项去掉负号和分母后的整数为
$$
\begin{aligned}
D={}&k^3a(a-1)(a-2)(a-3)\\
 &+k^2(k-1)\bigl(4a^2(a-1)(a-2)+3a^2(a-1)^2\bigr)\\
 &+6k(k-1)(2k-1)a^3(a-1)+(k-1)(2k-1)(3k-1)a^4 .
\end{aligned}
$$
模 $m^5$ 的展开给出
$$
576k^4x\equiv24\bigl(4kP(m)-Dm^4\bigr)\pmod{m^5}.
$$
把已经得到的整数等式 $36k^3x=6P(m)$ 乘以 $16k$ 并代入，得到 $m\mid24D$。[四次项的整除证明](SepticDivisibility.lean)

这里 $a\ge3$、$k\ge1$。有 $(k-1)+(a-3)\le D\le26k^3a^4$。唯一可能让 $D=0$ 的组合是 $(a,k)=(3,1)$。这时 $b=7$，前稿的模 3 判据给出 $r\equiv1\pmod3$。因 $r-1\mid p+1$，$p^3+1$ 中因子 3 的个数比 $r^7-1$ 中的多，故等式不成立。[模 3 判据](../general-gap/OriginalTarget.lean) · [公因数的赋值引理](../quotient/QuotientLocal.lean)

其余情况 $24D>0$。又因 $m\le x\le (2g)^7$，所以 $t\le128g^6$。与反设 $128b^6<t$ 比较，必有 $b<g$。因此
$$
0<24D\le624k^3a^4\le128b^7<tg=m.
$$
这和 $m\mid24D$ 矛盾，商界得证。[正性与大小的 Lean 估计](SepticBounds.lean)

## 从商界排除全部指数

前稿从 Bennett、Bugeaud、Mignotte 的定理 4 推出 $b<7563\log t$，其中 $\log$ 是自然对数。对 $T=10^{37}$，有 $\log T<86$ 和 $128(7563\cdot86)^6<T$。任取 $t\ge T$，令 $y=(\log t-\log T)/6\ge0$。由 $1+y\le e^y$ 得 $\log t<86e^y$，而 $Te^{6y}=t$，所以
$$
128(7563\log t)^6<t.
$$
假设有解便同时得到 $t\le128b^6$ 和 $128b^6<t$。原来两个余数类 $p\equiv-1,\ r\equiv1\bmod K$ 中，$r-1\mid p+1$ 已足以让前稿的商下界自动生效。[对数比较的 Lean 证明](SepticLog.lean) · [前稿的指数界](../quotient/QuotientSize.lean) · [原论文定理 4](https://irma.math.unistra.fr/~bugeaud/travaux/BBMshortDEF.pdf#page=4)

## 指数恰为 7 的两个结论

在原来的余数类里，$5\mid r-1$。若 $t\ge3$、$b=7$，则 $2\le a<7$ 且 $a$ 为奇数，只有 $a=3,5$ 两种可能。模 3 条件给出 $3\mid r-1$。分别取 $\ell=3,5$，因 $\ell\mid r-1\mid p+1$ 且 $\ell\nmid7$，原方程要求 $v_\ell(p+1)+v_\ell(a)=v_\ell(r-1)$，这排除了 $\ell\mid a$。两种指数都被排除。[独立短证 no_b_seven](SeventhOrder.lean)

对任意质数 $p,r\ge100$，只要 $r-1\mid p+1$ 且 $t>15\,059\,072$，同样可以排除 $b=7$。因为假定有解时 $r^7\equiv1\pmod m$ 自动成立，整数商界就给出 $t\le128\cdot7^6=15\,059\,072$。这两个结论均独立于对数估计。[一般底数的定理 no_b_seven_large](SeventhOrder.lean)

## Lean 复核

沿用 Lean 4.33.1、mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474` 和 formal-conjectures 提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。完整分支定理显式接受前稿的 `PaperTwoLogs`，即已发表的二对数估计在不同质底数上的特例。两次同余提升、商的整数上界和指数恰为 7 的排除均不依赖这项文献输入。[文献输入的 Lean 定义](../mirror/TwoLogs.lean)

先按[阶 5 的复核说明](../order-five/README.md)编译前置模块。在相同环境里，将下面的五个新模块编译到 `LEAN_PATH` 内的对象目录。

```sh
set -e
for m in SepticTaylor SepticDivisibility SepticBounds SepticLog SeventhOrder; do
  lean -j1 --root="$notes/order-seven" -o "$objects/$m.olean" "$notes/order-seven/$m.lean"
  leanchecker --verbose "$m"
done
```

[编译、内核重放与公理依赖记录](verification.txt)
