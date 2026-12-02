# A113609 原题的排除范围与固定底数判据

设 $N=p^a$、$N+2=r^b$，其中 $p,r$ 是质数，$a,b\ge2$。原题要求找到一个 $N\ge10^6$ 的例子。已知的 $25+2=27$ 达不到下限。本次仍未判定原题的真伪。若确有解，以下条件必须同时成立。

$$N>10^{80},\qquad p>100\,000,\qquad p\equiv2\pmod3.$$

后两项限制**较小数 $N$ 的质底数**，对指数没有上限。更一般地，每固定一个 $p$，下面的方法能把问题化成有限次精确计算。还缺少覆盖所有模 3 余 2 的大质数 $p$ 的论证。[原题](https://lefttosolve.com/p/OeisA113609.conjecture) · [固定版本的 Lean 原命题](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/113609.lean)

## 指数有一边是偶数时

两底数必为不同的奇质数。两指数也互素，因为公因数 $d\ge2$ 会使两个不同的正整数 $d$ 次幂相差 2，而相邻的两个正整数平方已经至少相差 3。Lean 用上游的原始定义证明了等价命题，其中 $a$ 是至少为 3 的奇数，$b\ge2$，且 $\gcd(a,b)=1$。[与原命题的等价证明](OriginalTarget.lean)

**若 $a$ 为偶数，唯一的一对是 $(25,27)$。** 这是 Nagell 的经典分类 $X^2+2=Y^n$ 在本题的特例。这里也给出了直接的 Lean 证明。令 $X=p^{a/2}$，由判别式为 $-8$ 的二次型约化及下节降幂引理得 $r=s^2+2$。当 $r>3$，$(r-1,|s|)$ 是 $x^2-ry^2=1$ 的正解，其第一坐标小于候选解的第一坐标 $X^2+1$，与候选解必须为最小正解矛盾。当 $r=3$，候选解是 $2+\sqrt3$ 的幂。它的第二坐标被 3 整除，故该幂次被 3 整除。把它写成 $(u+v\sqrt3)^3$，就有 $3^b=(u+1)(2u-1)^2$。若 $u>2$，右侧的两个底因子都必须被 9 整除，但 $2(u+1)-(2u-1)=3$。$u=1$ 不合条件，$u=2$ 给出 $25,27$。[Lean 证明](LowerSquare.lean) · [B. Sury 对 Nagell 定理的初等证明](https://www.isibang.ac.in/~sury/x2%2B2=y%5En.pdf)

**若 $b$ 为偶数，任何例子都有 $N>10^{17000}$。** 取任意质数 $\ell\mid a$，令 $X=r^{b/2}$，$Y=p^{a/\ell}$，则 $X^2-2=Y^\ell$。Katz 与 Pratt 的定理 1.2–1.5 给出 $Y>10^{1000}$，而 $\ell$ 必须是 $17\le\ell\le911$ 中模 24 余 $13,17,19,23$ 的 84 个质数之一。因此 $N=Y^\ell>10^{17000}$。这一步引用论文。另有一个已用 Lean 证明的固定底数检验。模 8 迫使 $p\equiv7\pmod8$，此时 $(N+1,p^{(a-1)/2}r^{b/2})$ 是 $x^2-py^2=1$ 的最小正解。每个正解的第二坐标都被 $p$ 整除。找到一个 $p\nmid y$ 的正解就能排除该 $p$。[Katz–Pratt 论文](https://arxiv.org/pdf/2507.12397) · [佩尔整除定理](GapStructure.lean) · [最小正解定理](../GapTwo.lean)

## 排除所有模 3 余 1 的较小质底数

若 $p\equiv1\pmod3$，则 $3\mid p^a+2=r^b$，迫使 $r=3$。此时 $3^b-2=p^a$ 正好落在 Bennett 与 Billerey 已经分类的情形：左边两个加数 $3^b$ 和 $-2$ 只含质因子 2 和 3，且互素，右边是完全幂。论文定理 7.1 的无穷族中，右边的底数只可能为 1、2 或 3，均与 $p^a=3^b-2>1$ 为奇数且与 3 互素矛盾。有限解中，第二个加数为 $-2$ 且第一个加数是奇数的唯一一项为 $27-2=5^2$。因此在原题的范围内 $r\ne3$。同一张表也排除了 $3^a+2=r^b$：有限例外没有第二个加数为 $+2$ 的一项，无穷族也不能给出所需的奇质底数。这一排除直接来自文献。[Bennett–Billerey，定理 7.1](https://arxiv.org/pdf/1603.07922#page=16)

所以任何可能的解都有 $p\equiv2\pmod3$。若 $b$ 为奇数，还有 $r\equiv1\pmod3$。若 $b$ 为偶数，则结合模 8 的要求得 $p\equiv23\pmod{24}$。这排除了无穷多个超过十万的 $p$。Lean 核验了在 $p,r\ne3$ 条件下的模 3 推论和模 24 推论。Bennett–Billerey 分类作为文献定理使用。[同余证明](OriginalTarget.lean)

## 任意较小质底数所强制的类数因子

令 $a=2i+1$，$h(-8p)$ 表示虚二次域 $K=\mathbb Q(\sqrt{-2p})$ 的类数，即其理想类群的元素个数。如果 $p^{2i+1}+2=r^b$，则 $r$ 上方一个素理想的类在这个群中**恰有阶 $2b$**。因此

$$2b\mid h(-8p).$$

这里 $p,r$ 为不同奇质数，$i\ge0,\ b\ge1$，$b$ 的奇偶性不限。具体数域的理想分解用下列书面论证给出。Lean 证明了其中的整数降幂，以及在给定表示条件下确定元素阶的群论定理。[整数降幂](GeneralDescent.lean) · [群论定理及其表示条件](GapStructure.lean) · [虚二次域的类群与二次型](https://math.stanford.edu/~conrad/154Page/handouts/picgroup.pdf)

**从解得到理想类。** 写 $\theta=\sqrt{-2p}$，$X=p^i$。整数环为 $\mathbb Z[\theta]$，元素 $\beta=2+X\theta$ 的范数为 $2r^b$。2 上方唯一的素理想 $Q=(2,\theta)$ 满足 $Q^2=(2)$，且非主，因为 $u^2+2pv^2=2$ 没有整数解。$r$ 不整除域判别式。若 $r$ 惰性，或 $r$ 分裂而两个素因子都整除 $(\beta)$，则 $\beta\in(r)$，与其常数项为 2 矛盾。由范数及素理想唯一分解，$(\beta)=QI^b$，其中 $I$ 是 $r$ 上方的一个素理想。记 $g=[I]$，$z=[Q]$，则 $g^b=z$，且 $z$ 的阶是 2。

**较早出现的同一理想类会给出较小的表示。** 写 $d=\operatorname{ord}(g)$。由于 $d\mid2b$ 而 $d\nmid b$，可写 $d=2k$、$b=k(2j+1)$，且 $g^k=z$。所以 $QI^k$ 是主理想，取整生成元 $u+v\theta$，其范数为 $2r^k$。其常数项 $u$ 为偶数。置 $s=v,t=u/2$，得 $r^k=ps^2+2t^2$。若 $r\mid t$，由等式及 $r\ne p$ 得 $r\mid s$，则生成元属于 $(r)=I\overline I$，这与 $QI^k$ 的分解矛盾。

**表示强迫 $t=\pm1$。** 令 $R=r^k$，$H=R^{2j+1}=pX^2+2$。展开 $(s\sqrt p+t\sqrt{-2})^{2j+1}=U\sqrt p+V\sqrt{-2}$，得到 $H=pU^2+2V^2$ 且 $t\mid V$。从 $(U,V)=(s,t)$ 出发，每次多乘 $(s\sqrt p+t\sqrt{-2})^2$。整数递推保持 $r\mid(tU-sV)$ 和 $r\nmid V$，详见代码中的 **odd_power_rep**。消去 $H$ 得
$$p(U-XV)(U+XV)=H(1-V^2).$$
因为 $r\nmid 2pXV$，两个因子不能同时被 $r$ 整除，所以 $H=r^b$ 整除其中一个。而
$$(pXU\pm2V)^2+2p(U\mp XV)^2=H^2$$
说明两个因子的绝对值都小于 $H$。被整除的因子为零，代回得到 $V^2=1$，从而 $t=\pm1$，即 $R=ps^2+2$。

**最小正解排除 $j>0$。** 取 $D=pR$，则 $(H-1,XR^j)$ 和 $(R-1,|s|)$ 都满足 $x^2-Dy^2=1$。前一个点的第一坐标左右是 $p^{2i+1}$ 和 $r^b$，所以按已证定理它必须是最小正解。若 $j>0$，第二个点的第一坐标严格较小。故 $j=0$，$b=k$，所求阶为 $2b$。[原来的佩尔定理](../GapTwo.lean) · [对任意系数的证明](GeneralDescent.lean)

此前底数 5 的笔记已对 $5X^2+2$ 给出降幂。Patel 研究了固定系数的 $C_1X^2+C_2=Y^n$，其方法也使用虚二次域的类数。本节利用本题额外的条件 $X=p^i$，通过佩尔方程得到上述精确阶。[底数 5 的笔记](../base-five/README.md) · [Patel 论文](https://arxiv.org/abs/1910.07453)

## 固定底数直到十万，不限制指数

当 $b$ 为奇数时，取任意奇质数 $\ell\mid b$。整除条件给出 $\ell\mid h(-8p)/2$，而 $\gcd(a,b)=1$ 给出 $\ell\nmid a$。因此固定 $p$ 后只需检查有限个 $\ell$。取偶周期 $T=\ell F$，对每个满足 $\ell\mid(q-1)$ 且 $(q-1)\mid T$ 的辅助质数 $q$，保留使 $p^a+2$ 在模 $q$ 下可能为 $\ell$ 次幂的指数余数。幂剩余表包含 $0=0^\ell$，以免漏掉 $q=r$。当 $q=p$ 时直接检验 2。

从 3 到 $100\,000$ 共有 9,591 个奇质数。用约化二次型逐个计算类数，并与 PARI 的 **qfbclassno** 核对。枚举每个三元组 $|B|\le A\le C$、$4AC-B^2=8p$，在 $|B|=A$ 或 $A=C$ 时只计 $B\ge0$。这是基本判别式，所得二次型都是本原的。共有 14,205 对 $(p,\ell)$ 需要检查。

| 检查 | 排除或处理的 $(p,\ell)$ 对数 |
| --- | ---: |
| $F=60$ 的指数余数筛 | 13,339 |
| $F=840$ 继续筛 | 853 |
| $F=2520$ 继续筛 | 6 |
| 转为 Thue 方程 | 7 |

最后七对为 $(241,5),(727,3),(3373,3),(6857,3),(19681,3),(29789,3),(50651,3)$。置 $v=a\bmod\ell$、$W=p^{(a-v)/\ell}$、$Z=r^{b/\ell}$，得到二元整系数方程
$$Z^\ell-p^v W^\ell=2,\qquad 1\le v<\ell.$$
这也给出了对任何固定 $p$ 使用的后备算法，因为每一个都是次数至少三的不可约 Thue 方程。用 PARI 的 **thueinit** 设标志 1 后运行 **thue**，无条件求解本次的 16 个方程。所有非空结果都只有 $v=1,W=1$ 的解，迫使 $a=1$。例如 $3^5-241=2$ 对应的较小数 241 是质数。[计算程序](small_bases.py) · [完整的七组整数解及筛选计数](bases-100000.json) · [PARI 对 thue 的说明](https://pari.math.u-bordeaux.fr/dochtml/ref-stable/Polynomials_and_power_series.html#thue)

当 $b$ 为偶数时，余下 $p\equiv7\pmod8$ 的 2,399 个质数。程序逐个用连分数找到 $x,y>0$，直接核验 $x^2-py^2=1$ 且 $p\nmid y$，全部排除。对更大的固定 $p$，即便 $p\mid y$，原方程的中点也必须是佩尔方程最小正解的第一坐标，所以只需检查这个点左右的两个整数。固定 $p$ 的有限性本身也已由 Bennett–Billerey 的定理 1.1 推出，取 $S=\{2,p\}$ 即可。这里的类数整除式给出了要枚举的具体指数。[Bennett–Billerey，定理 1.1](https://arxiv.org/pdf/1603.07922#page=2)

## 独立于底数上限的区间搜索

讨论板 #571958 报告了 $10^6\le N\le10^{45}$ 的排除结果。#585843 已指出两个平方分支可用的文献定理，以及双奇指数分支中的最小佩尔解。这里直接从 $10^6$ 开始重算到 $10^{80}$。[讨论板原始记录](https://lefttosolve.com/api/desk/board?problem=OeisA113609.conjecture&since=571957)

两个指数都是奇数时，各取一个质因子。它们互不相同。按大小记为 $e>f$，使 $u^e\pm2=v^f$。即使 $a,b$ 为合数，这也覆盖原题，因为 $u,v$ 可以是合数。只需处理 $(e,f)=(5,3),(7,3),(7,5)$ 和 $e\ge11$。[Lean 对质指数的分类](OriginalTarget.lean)

- 对前三组指数，主程序用同余筛枚举 $u\le\lfloor(10^{80}+2)^{1/e}\rfloor$ 的奇数。每个模数都包括 $0$ 这个幂剩余，正负两个差分别处理。所有 $u\ge3$ 均在同余筛中被排除。[主程序](search.cpp) · [各组计数](interval-80.txt)
- 独立复核改用有符号的 $x$，只检查 $x^e+2$。先枚举两端任意质底数不超过 997 的情形，再用两组互素模数和中国剩余定理枚举其余候选。三组指数分别产生 504,498,816、1,654,027、337,087 个进入后续同余检验的值。每组最后都恰好留下控制值 $x=-1$，即 $(-1)^e+2=1^f$。[独立复核程序](audit_low.cpp) · [复核输出](audit-80.txt)
- 对 $e\ge11$，有 10,117,391 对奇数底数与质指数。分别用 GMP 和 PARI 的完全幂检验检查 20,234,780 个落在区间内的相邻值，都没有命中。[PARI 复核](audit_high.gp) · [两次复核的输出](audit-80.txt)

## 尚缺的一步

续稿已在 $p\equiv2\pmod3$ 的范围内，排除 32 个等差数列中的所有质底数，并给出了类数与正佩尔解配合使用的实例。[后续定理与同余证书](../class-pell/README.md)

对每个 $p$ 有限，仍留下无穷多个 $p$。单靠一张预先固定的同余表也无法结束证明。对任意模数 $M\ge1$ 和任意奇数 $a$，狄利克雷定理给出任意大的不同质数 $p\equiv-1$、$r\equiv1\pmod M$，它们满足 $p^a+2\equiv r^b\pmod M$。这解释了为什么上面的算术筛每次要利用当前 $p$ 的类数及实际余数。它并未给出原等式的整数解。[Lean 中的 local_survivors](OriginalTarget.lean)

## 复现

数值部分在 64 位 Linux 上使用 GMP 6.3.0 和 PARI/GP 2.15.4。在本目录运行以下命令。

```sh
g++ -std=c++17 -O3 -fopenmp search.cpp -lgmpxx -lgmp -o gap-scan
g++ -std=c++17 -O3 -fopenmp audit_low.cpp -lgmpxx -lgmp -o audit-low
OMP_NUM_THREADS=6 ./gap-scan 80
OMP_NUM_THREADS=6 ./audit-low
gp -fq audit_high.gp
python3 small_bases.py 100000 --gp gp
```

Lean 使用 4.33.1，mathlib 提交为 **0df444a360eaa60ab8c11dca51a86af692955474**。以下命令从已取得依赖构建缓存的 formal-conjectures 项目根目录运行，上游提交为 **9097e2f90e66d2f6244209cb1c07f7120d17ec53**。把第一行路径换成本地 A113609 目录。

```sh
notes=/absolute/path/to/A113609
set -e
lake build FormalConjecturesUtil
objects=$(mktemp -d)
mkdir -p "$objects/FormalConjectures/OEIS"
export LEAN_PATH="$objects:$(lake env printenv LEAN_PATH)"
lean --root=. -o "$objects/FormalConjectures/OEIS/113609.olean" FormalConjectures/OEIS/113609.lean
lean --root="$notes" -o "$objects/GapTwo.olean" "$notes/GapTwo.lean"
for m in GeneralDescent GapStructure LowerSquare OriginalTarget; do
  lean --root="$notes/general-gap" -o "$objects/$m.olean" "$notes/general-gap/$m.lean"
  leanchecker --verbose "$m"
done
```

本次从空对象目录重编了上述六个模块，四个新模块都通过内核回放。15 个公开定理的公理依赖均只含 Lean 的标准公理 **propext**、**Classical.choice**、**Quot.sound**。上游文件的原猜想仍有占位证明，但本次定理只使用它定义的质数幂谓词，公理依赖中没有 **sorryAx**。具体二次数域的理想分解由上面的书面证明给出，Bennett–Billerey 的分类和 Katz–Pratt 的界引用相应论文，两项大规模计算可用所附程序复核。[15 个定理的公理依赖输出](lean-axioms.txt)
