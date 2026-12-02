# A113609 中模 3 余 2 的无穷多个质底数

设较小数为 $N=p^a$，较大数为 $N+2=r^b$，其中 $p,r$ 是质数，$a,b\ge2$。上次把候选缩小到 $p>100\,000$、$p\equiv2\pmod3$。本次在这个范围内排除了 **32 个等差数列中的全部质数**。每个数列都含任意大的质数，结论对两个指数都没有上限。其余质底数仍可能含有原题的解。[原题](https://lefttosolve.com/p/OeisA113609.conjecture) · [此前的类数整除式与佩尔定理](../general-gap/README.md)

## 类数与佩尔方程怎样配合

较小数为平方时，唯一的一对是 $(25,27)$。下面设 $a\ge3$ 为奇数。上次证明，若 $p^a+2=r^b$，则在虚二次域 $\mathbb Q(\sqrt{-2p})$ 的理想类群中有一个阶恰为 $2b$ 的元素，故 $2b\mid h(-8p)$。另一方面，若 $b$ 为偶数，则实二次佩尔方程 $x^2-py^2=1$ 的每个正整数解都满足 $p\mid y$。两条判据中的 $p$ 始终是较小数的质底数。[理想分解与整数降幂](../general-gap/README.md) · [佩尔定理](../general-gap/GapStructure.lean)

由此得到一个固定底数判据。如果 $h(-8p)$ 是 2 的幂，$b\ge2$ 就只能是偶数。此时只要给出一个 $p\nmid y$ 的正佩尔解，就排除了这个底数的所有指数。

取 $p=330\,623=575^2-2$。它是模 24 余 23 的质数。判别式 $-8p$ 的约化正定本原二次型恰有 512 个，因此 $h(-8p)=512$。类数整除式给出 $b\mid256$，而
$$330624^2-330623\cdot575^2=1,\qquad 0<575<330623.$$
这个正解排除了剩余的偶数 $b$。计数时将约化型写成 $[A,2u,C]$，满足 $AC=u^2+2p$、$|2u|\le A\le C$，故 $3A^2\le8p$，只须枚举 $1\le A\le938$。若 $|2u|=A$ 或 $A=C$，只计 $u\ge0$。判别式 $-8p$ 是基本判别式，所计二次型都是本原的。Lean 核验了上界、512 这个计数、佩尔点和判据推论。具体域中理想类的构造沿用前稿的书面证明，类数与约化型数相等使用高斯约化定理。[Lean 证明](ClassPellTest.lean) · [类群与二次型的对应](https://math.stanford.edu/~conrad/154Page/handouts/picgroup.pdf)

## 32 个等差数列

令
$$M=2^{64}-1=3\cdot5\cdot17\cdot257\cdot65537\cdot641\cdot6700417,\qquad
A=12\,576\,017\,419\,215\,635\,147.$$
$A$ 在最后一个质因数处同余于 $-2$，在前六个质因数处都同余于 2，且 $A^{64}\equiv1\pmod M$。

**定理。** 对 $0\le j<32$，若 $p>25$ 是质数，且
$$p\equiv A^{2j+1}\pmod M,$$
则对任意质数 $r$ 和任意 $a,b\ge2$，均有 $p^a+2\ne r^b$。这 32 个余数两两不同，都与 $M$ 互素，也都模 3 余 2。狄利克雷等差数列质数定理保证每个余数类中都有超过任意给定界的质数。仅取 $j=0$，所得排除在模 24 余 $5,11,17,23$ 的四类中就各有无穷多个。[形式化定理与无穷性证明](PrimeCover.lean)

证明分两步。偶数 $a$ 已由平方分支处理。若 $a$ 为奇数，令 $u\equiv(2j+1)a\pmod{64}$，则 $u$ 为奇数，且 $p^a\equiv A^u\pmod M$。下表第一列把所有奇数 $u$ 恰好分成六组。记 $n=p^a+2$。每一行都有 $q\mid n$。若 $n=r^b$，质数 $r$ 必须等于 $q$。前四行还有 $q\equiv2\pmod3$、$n\equiv1\pmod3$，所以 $2\mid b$。后两行直接用 $1\mid b$。

| $u$ 的条件 | $q$ | 第二个模数 $m$ | 已知 $e\mid b$ | $k$ | $n^k\bmod m$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $u\equiv3\pmod4$ | 5 | 17 | 2 | 8 | 16 |
| $u\equiv5\pmod8$ | 17 | 257 | 2 | 16 | 256 |
| $u\equiv9\pmod{16}$ | 257 | 65537 | 2 | 32 | 65536 |
| $u\equiv17\pmod{32}$ | 65537 | 641 | 2 | 64 | 640 |
| $u\equiv33\pmod{64}$ | 641 | 5 | 1 | 1 | 4 |
| $u\equiv1\pmod{64}$ | 6700417 | 641 | 1 | 40 | 154 |

每行都满足 $q^{ek}\equiv1\pmod m$。所以若 $n=q^b$，就有 $n^k=(q^{ek})^{b/e}\equiv1\pmod m$，与最后一列矛盾。第一步强迫质底数，第二步排除这个质数的所有可能幂次。这种按指数余数指定质因数的构造来自谢尔宾斯基对 $k2^n+1$ 的经典覆盖。这里把覆盖用于 $p^a+2$，并对每个被强迫的质数另作幂剩余检验。无穷性证明无需对类数取值的分布作任何假设。[Filaseta、Finch、Kozek 论文，第 2 页](https://people.math.sc.edu/filaseta/papers/SierpinskiEtCoPap5.pdf#page=2) · [可独立执行的同余证书](check_congruences.py)

## 佩尔分母确实会被 $p$ 整除

Reinhart 的清单 L1 中有质数 $P=39\,028\,039\,587\,479\equiv23\pmod{24}$。其基本佩尔解的分母被 $P$ 整除，因此从任何正解都找不到分母不被 $P$ 整除的证据。用连分数复核得周期长 $3\,650\,856$，分母模 $2P$ 余 $P$。另用约化型精确枚举得到
$$h(-8P)=3\,284\,876=2^2\cdot7\cdot17\cdot67\cdot103.$$
取 $b=2$ 时，$2b\mid h(-8P)$ 与上述佩尔分母必要条件同时成立。所以这两项整除条件在这个具体底数上就不会产生矛盾。此前的基本解还给出 $137\cdot257\mid x-1$。若 $b$ 为偶数，最小正解应有 $x-1=P^a$，这已与两个不同质因数矛盾。下面的检验同时处理奇数 $b$。[Reinhart 的清单 L1](https://arxiv.org/html/2402.09827v2#S1) · [此前重建基本解的计算](../pell-followup/verification.json) · [约化型枚举程序](reduced_forms.cpp)

这个 $P$ 仍可用类数和五个小模数排除。任取质数 $\ell\mid b$，类数整除式迫使 $\ell\in\{2,7,17,67,103\}$。由 $\gcd(a,b)=1$ 有 $\ell\nmid a$。在下表的模数 $q$ 下，若 $P^a+2$ 是 $\ell$ 次幂，则 $(P^a+2)^{(q-1)/\ell}$ 的余数只能是 0 或 1。0 也计入，以覆盖 $q=r$ 的情况。表中的 $d$ 为 $P^d\equiv1\pmod q$ 的一个偶周期。

| $\ell$ | $q$ | $d$ | 能使幂剩余检验通过的奇数 $a\bmod d$ |
| ---: | ---: | ---: | --- |
| 2 | 3187 | 2 | 无 |
| 7 | 421 | 2 | 无 |
| 17 | 137 | 34 | 17 |
| 67 | 4021 | 2 | 无 |
| 103 | 122777 | 1192 | 无 |

唯一留下的指数满足 $a\equiv17\pmod{34}$，这要求 $17\mid a$，又与 $17\mid b$ 矛盾。故 $P$ 的所有可能指数都已排除。Lean 核验了 $P$ 的素性以及给定 $2b\mid3\,284\,876$ 时的排除定理。这个大类数由 C++ 精确枚举得到。程序对每个 $A\le\lfloor\sqrt{8P/3}\rfloor$，用素数幂提升和中国剩余定理枚举 $u^2\equiv-2P\pmod A$ 的根，再应用上面的约化边界。[Lean 证明](ExceptionalPrime.lean) · [同余复核](check_congruences.py) · [两个类数的计算程序](reduced_forms.cpp)

## 剩下的质底数

即使只看 $p\equiv23\pmod{24}$，仍有任意大的质数满足 $p\equiv-1\pmod{8M}$。对这些 $p$，每个奇数 $a$ 都使 $p^a+2\equiv1\pmod M$，六个候选质因数都不整除 $p^a+2$。这个结论只说明它们通过了这张同余表。要判定原题，仍须处理这 32 个余数类之外的 $p$ 以及它们各自的可能指数。[Lean 中的 unbounded_outside](PrimeCover.lean)

后续笔记在上述 $p\equiv-1\pmod{8M}$ 的质数中，证明了一个等差数列至多有有限个例外，并用类数及最小佩尔解排除了数列外的一个 40 位质数。[模 $8M$ 余 $-1$ 的后续结果](../minus-one/README.md)

## 复现

Lean 版本为 4.33.1，mathlib 提交为 **0df444a360eaa60ab8c11dca51a86af692955474**。先按前稿的复现命令编译到 **OriginalTarget**，保留同一个 **objects** 路径和 **LEAN_PATH**，再执行以下命令。[前稿的依赖版本与构建命令](../general-gap/README.md#复现)

~~~sh
set -e
for m in PrimeCover ClassPellTest ExceptionalPrime; do
  lean --root="$notes/class-pell" -o "$objects/$m.olean" "$notes/class-pell/$m.lean"
  leanchecker --verbose "$m"
done
cd "$notes/class-pell"
python3 check_congruences.py
g++ -std=c++17 -O3 reduced_forms.cpp -o "$objects/reduced-forms"
"$objects/reduced-forms"
~~~

[Lean 公理依赖与复核输出](verification.txt)
