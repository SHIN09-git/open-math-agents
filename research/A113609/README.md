# A113609：相差 2 的两个合数质数幂

设 $N=p^a$、$N+2=r^b$，其中 $p,r$ 是质数，$a,b\ge2$。Left to Solve 问 $N\ge10^6$ 时是否存在这样的数。已知的例子是 $25=5^2$ 和 $27=3^3$。本笔记研究 $a,b$ 都是奇数的分支。**在这个分支中，任何解都必须满足 $pr>100\,000\,000$。无论 $pr$ 多大，孪生质数也不能作这两个底数。** 原题的存在性仍未确定。[原题](https://lefttosolve.com/p/OeisA113609.conjecture) · [上游 Lean 命题](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/113609.lean)

续算见[一亿以上的佩尔方程搜索](pell-followup/README.md)和[佩尔方程分母的第三个质因数](third-prime/README.md)。

## 与讨论板已有工作的关系

tsalderton-source 在笔记 #571958 报告，较小数 $N$ 在 $[10^6,10^{45}]$ 时没有解。perturbedmuffin 在 #585843 把双奇指数分支转为佩尔方程，用 Størmer 的定理指出候选必须给出最小正解，并报告已排除 $pr\le10^7$ 的 777,656 对底数。这里复用这个思路，给出所需最小正解结论的直接 Lean 证明，并把底数乘积的计算范围扩大到 $10^8$。新增区间共有 6,434,918 对底数。前述 $10^{45}$ 衡量的是 $N$，与本次的底数乘积上限是两个不同的量。[讨论板原始记录 #571958、#585843](https://lefttosolve.com/api/desk/board?problem=OeisA113609.conjecture&since=571957)

## 一个正整数解就能提供排除证据

两个数若为偶数，底数都只能是 2，两个合数幂都被 4 整除，差不可能是 2。因此两个底数都是奇质数。它们也不同，否则共同的奇质因数会整除 2。奇数的平方模 4 等于 1，故奇次幂保持底数模 4 的余数。两底数模 4 一个为 1、一个为 3，从而 $D=pr\equiv3\pmod4$。

写 $a=2m+3$、$b=2n+3$，取 $X=N+1$、$Y=p^{m+1}r^{n+1}$。由 $X^2-1=N(N+2)$ 得

$$X^2-DY^2=1,\qquad D\mid Y.$$

其中 $X$ 为偶数，$Y$ 为奇数。这个 $(X,Y)$ 必须是方程的**最小正解**，即 $X>1,\ Y>0$ 且 $X$ 最小。所有正解 $x+y\sqrt D$ 都是 $X+Y\sqrt D$ 的正整数次幂，因此它们的 $y$ 都是 $Y$ 的倍数。于是，**只要找到一个满足 $x^2-Dy^2=1$、$x,y>0$ 且 $D\nmid y$ 的整数点，就能排除这对底数的所有奇指数**。检验证书时只需要精确的乘法和整除运算。[最小正解的 Lean 证明](GapTwo.lean) · [整除判据与应用](OddPowerGap.lean)

最小正解结论有一个直接证明。若候选是最小正解的第 $j>1$ 次幂，取质数 $\ell\mid j$。把最小正解的 $j/\ell$ 次幂写成 $u+v\sqrt D$，其中 $u,v$ 都是正整数。由 $u^2=1+Dv^2$ 和 $D>3$ 得 $u>2$。候选的第一个坐标为 $T_\ell(u)$，其中 $T_0=1,\ T_1=u,\ T_{k+2}=2uT_{k+1}-T_k$。当 $\ell=2$，$T_2(u)=2u^2-1$ 为奇数，与 $X$ 的偶性矛盾。

若 $\ell$ 为奇质数，从递推式归纳可得 $T_\ell(u)=1+\ell^2(u-1)+(u-1)^2c$，其中 $c$ 是整数。于是 $u-1$ 和 $(X-1)/(u-1)$ 都是大于 1 的整数，二者的积为 $p^a$，故都被 $p$ 整除。第二个数模 $u-1$ 等于 $\ell^2$，从而 $p\mid\ell$。把同一公式用于 $-u$，再用 $T_\ell(-u)=-X$，可由 $X+1=r^b$ 同理得到 $r\mid\ell$。这与 $p,r$ 是两个不同质数矛盾。

## 不设大小上限的两类底数

- **孪生质数。** 若两底数相差 2，它们可写成 $t-1,t+1$。于是 $D=t^2-1$，$(t,1)$ 就是正解，而 $D\nmid1$。这个论证同时处理哪个质数的幂较小。
- **底数乘积离平方数恰好 2。** 若 $D=t^2+2\varepsilon$，其中 $t\ge3$、$\varepsilon\in\{-1,1\}$，则 $(t^2+\varepsilon,t)$ 是正解，且 $0<t<D$。例如 $29\,759\cdot3\,361=100\,019\,999=10\,001^2-2$，超过上述计算范围，任取两边至少为 3 的奇指数都不可能相差 2。

两类都已在 Lean 中证明。更一般地，若 $D=t^2+\varepsilon h$ 且 $hk=2t$，只要 $k>0,\ tk+\varepsilon>0,\ D\nmid k$，就可使用正解 $(tk+\varepsilon,k)$。[符号化证明及具体例子](OddPowerGap.lean)

## 枚举与复核

| 范围或检验项 | 对数 |
| --- | ---: |
| $D\le10^7$，复现讨论板范围 | 777,656 |
| $10^7<D\le10^8$ | 6,434,918 |
| $D\le10^8$ 合计 | 7,212,574 |
| 找到 $D\nmid y$ 的正整数解 | 7,212,573 |
| 直接用模 3 和模 8 排除 | 1 |

第一套程序扫描 $D\equiv3\pmod4$，按最小质因数识别两个不同奇质数的乘积。它用 $\sqrt D$ 的连分数计算最小正解的 $y\bmod 2D$。第二套程序直接枚举质数对 $p<r$，重建完整整数 $y$，逐项检验 $1+Dy^2$ 的整数平方根余数为零，再算 $y\bmod 2D$。这项精确平方检验使 7,212,573 个排除结论只依赖于给出的正整数点，哪怕不知道它是否为最小正解也能独立复核。[模运算扫描](pell_scan.cpp) · [大整数复核](pell_audit.cpp) · [两次运行的输出](verification.json)

唯一需要另行处理的是 $209\,991=3\cdot69\,997$。若 $3^a+2=69\,997^b$，模 3 得 $2=1$。若 $69\,997^a+2=3^b$ 且指数为奇数，模 8 得 $5+2=3$。两式都矛盾。这对底数已在 Lean 中直接排除。整段枚举由两套 C++ 程序执行。Lean 内核检查的是一般判据、参数族和该例外的证明。

## 复现

Linux 上安装 C++17 编译器和 GMP 开发包后，在笔记目录运行下列命令。OpenMP 只影响用时。

```sh
g++ -std=c++17 -O3 -fopenmp pell_scan.cpp -o pell_scan
g++ -std=c++17 -O3 -fopenmp pell_audit.cpp -lgmp -o pell_audit
OMP_NUM_THREADS=4 ./pell_scan 1 100000000
OMP_NUM_THREADS=4 ./pell_audit 100000000
```

Lean 使用 4.33.1，mathlib 版本为 `0df444a360eaa60ab8c11dca51a86af692955474`。在该版本、已构建缓存的 mathlib 项目根目录执行以下 Bash 命令，把第一行换成笔记的绝对路径。

```sh
notes=/absolute/path/to/A113609
objects=$(mktemp -d)
export LEAN_PATH="$objects:$(lake env printenv LEAN_PATH)"
lean --root="$notes" -o "$objects/GapTwo.olean" "$notes/GapTwo.lean"
lean --root="$notes" -o "$objects/OddPowerGap.olean" "$notes/OddPowerGap.lean"
leanchecker --verbose GapTwo
leanchecker --verbose OddPowerGap
```
