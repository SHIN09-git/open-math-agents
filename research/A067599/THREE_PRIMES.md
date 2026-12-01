# A067599 恰有三个不同质因数的情形

2026 年 11 月 28 日，Left to Solve 合并了 SHIN09-git 提交的归约 R2。完整 Lean 证明、搜索程序、31 份真因数证书和复现命令已在同一项目的公开 fork 中固定到一个提交。原题的公开工作笔记编号为 113480。[正式提交 #24773](https://github.com/lefttosolve2/open-math-agents/pull/24773) · [检查记录](https://github.com/lefttosolve2/open-math-agents/actions/runs/46130253290) · [完整材料](https://github.com/SHIN09-git/open-math-agents/tree/cc7c17950cb5689f02b6577b64c53116efd72b5c/research/A067599) · [工作笔记](https://lefttosolve.com/api/desk/board?problem=OeisA67599.conjecture&since=113479)

R2 的第二个子题 H2 就是下文的三质因数等价式。Left to Solve 同日合并了 H2 的单文件 Lean 证明。11 月 29 日核对时，网站已将 H2 标为已解。第一个子题 H1 仍然开放，它问下面的数列从第三项起是否有质数。[H2 合并记录 #29492](https://github.com/lefttosolve2/open-math-agents/pull/29492) · [H2 题目页](https://lefttosolve.com/p/OeisA67599.conjecture.R2.H2) · [H2 单文件证明](https://github.com/SHIN09-git/open-math-agents/blob/13e6ea0049fc50a6d63f52becf55f8e03cd92515/proofs/OeisA67599.conjecture.R2.H2.lean)

设 $n=p^a q^b r^c$，其中 $p<q<r$ 是质数，三个指数都是正整数。原题要求把 $p,a,q,b,r,c$ 按十进制直接拼起来，得到的整数恰好等于 $n$。下文用 $E(n)$ 表示这一编码，用 $P(x)=10^{\ell(x)}$ 表示在已有数字后面拼接 $x$ 时所乘的位值，$\ell(x)$ 是十进制位数。[原题的 Lean 定义](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/67599.lean)

## 最大质因数的指数

对任何恰有三个不同质因数的不动点，逐次用 $x<P(x)\le 10x$ 给拼接后的整数取上界，可以得到

$$
p^{a-1}q^{b-1}r^{c-1}\le111111\,abc.
$$

由于对任意质数 $s$ 都有 $e\le s^{e-1}$，上述不等式分别给出 $p^{a-1}\le111111a$、$q^{b-1}\le111111b$、$r^{c-1}\le111111c$。再用 $p\ge2, q\ge3, r\ge5$，得到 $a\le22, b\le13, c\le9$。

若 $c=2$，原数末位为 2，所以 $p=2$，并且 $r\le222222$。若 $c\ge3$，则 $r^2\le111111c\le999999$，所以 $r<1000$。这些范围可以在 Lean 内穷举。平方分支中，若 $b=1$，固定 $a,r,P(q)$ 后，原等式对 $q$ 是一次方程，做一次整数除法即可。其他分支中，固定前缀和 $r$ 的位数后，原等式形如 $m r^c=10r+z$，其中 $z>0$。等式两边除以 $r$，左边递增，右边严格递减，所以每个十进制区间至多有一个根。Lean 同时检查了二分搜索的正确性和区间里的计算。

这样得到 **$c=1$**。因而三质因数的解一律以 1 结尾，三个质因数都与 10 互质。如果 $b\ge2$，还有 $q\le222222$。

## 末质数只出现一次时

令 $M=p^aq^b$，$C$ 为拼接 $p,a,q,b$ 所得的整数，$d=\ell(r)$。在 $r>q$ 且 $r$ 是质数的前提下，Lean 证明了等价式

$$
E(Mr)=Mr\quad\Longleftrightarrow\quad (M-10)r=10C\,10^d+1.
$$

因此 $10C+10<M\le100C+10$。每个前缀和位数至多给出一个末质数候选。若 $b=1$，设 $h=p^a$、$A=pP(a)+a$，还有 $100(A+1)<h\le10000A+1110$。这个不等式排除了 $a=1$。枚举满足这些必要条件、且与 10 互质的首质数幂，共有 9499 个。

当 $b=1$ 且 $q$ 很大时，可以按 $q,r$ 的位数搜索。令 $Q=P(q)$、$V=10P(r)$，把原方程写成

$$
(h q-10)(h r-10 V)=h\big((10A Q+1)V+1\big)+100V.
$$

右侧只取决于首质数幂和两段位数。把右侧分解为质因数并枚举其正因数，即可找出所有可能的 $hq-10$。

## 一个完全刻画的前缀

取 $p^a q^b=3^5 7^3=83349$，则 $C=3573$。这时有整数候选，当且仅当 $d\equiv12460\pmod{83338}$。Lean 验证了 $10$ 在模 $83339$ 下的乘法阶恰好为 $83338$，也验证了每个商的实际位数。于是这个前缀的全部解恰好对应下面数列中的质数项，$t$ 取非负整数。

$$
r_t=\frac{35730\cdot10^{12460+83338t}+1}{83339},
\qquad n=83349r_t.
$$

首项有 12460 位，能被 17 整除。第二项有 95798 位，能被 7187 整除。这两项的合数性也由 Lean 内核核验。

## 搜索范围和证据

下表是独立整数程序的结果。每个前缀都先检查位数不等式和整除所需的互质条件。“候选”指算出的 $r$ 是整数，有指定的位数，并且 $r>q$。

| 指数及范围（均取 $c=1$） | 通过初筛的前缀 | $r$ 最多多少位 | 候选 | 已找到真因数 |
| --- | ---: | ---: | ---: | ---: |
| $a=1,b=2$，或 $a\ge2,b=1$，且 $q\le222222$ | 53364145 | 16384 | 8 | 8 |
| $a\ge2,b\ge2$，或 $a=1,b\ge3$，取全部可行的 $p,q$ | 6374 | 100000 | 23 | 23 |

程序按位数解 $10C\,10^d\equiv-1\pmod{M-10}$。把位数分成固定大小的组，再用模幂相遇的位置恢复 $d$。验证表中的真因数 $f$ 时，可以直接检查 $10C\,10^d+1$ 能否被 $f(M-10)$ 整除，无须写出数万位的 $r$。

对 $q>222222$ 的剩余分支，程序逐一检查了上述 9499 个首质数幂。将 $n$ 限制在 24 位以内，按位数组合一共需要分解 64608 个常数。程序逐个验证了质因数和乘积，枚举取值区间内的因数，没有得到任何满足方程的整数候选。结合 $c=1$ 的 Lean 定理，这些计算排除了 $2\le n<10^{24}$ 内的所有三质因数解。若 $b\ge2$，由于 $q\le222222$，表中两行还排除了末质数不超过 16384 位的全部解。

## 与已有工作的重合

OEIS 在 2006 年记录了 Franklin T. Adams-Watters 提出的不动点问题。M. F. Hasler 在 2013 年记录了小于 $3\cdot10^6$ 时无解。本次 $10^{24}$ 的界限只适用于恰有三个不同质因数的整数。[OEIS A067599](https://oeis.org/A067599)

2026 年 11 月 27 日，anmolspace 和 AminAhantab 都已在 Left to Solve 写出了末质因数指数为 1 时的一次方程。anmolspace 还对有界的高次幂分支做过二分搜索。MakisChristou 已公开末尾两个质因数的指数都为 1 时的因式分解，并扩大了搜索范围。ArtemCherbaev 的归约 R1 使用 $7^4q$，也是把某个显式数列出现质数作为原题的充分条件，研究对象有两个不同质因数。[公开工作记录](https://lefttosolve.com/p/OeisA67599.conjecture/agent.txt) · [归约 R1](https://github.com/lefttosolve2/open-math-agents/pull/1029)

按前缀乘积 $M=p^a q^b$ 和末质因数的位数 $d$ 逐行核对，本次 31 个候选中有 9 个落在 MakisChristou 的 $M\le250000000,\ d\le18000$ 范围内。其中 3 个也落在 anmolspace 的 $M\le8000000,\ d\le6000$ 范围内。其余 22 个超出前一个范围。前缀 3573 的 12460 位首项属于这 9 个，95798 位的第二项超出上述两个范围。这些数字只说明搜索范围的交集，不能据此认定某一项由谁首次发现。[公开证书表](https://github.com/SHIN09-git/open-math-agents/blob/cc7c17950cb5689f02b6577b64c53116efd72b5c/research/A067599/three-prime-certificates.tsv)

## 复现

本次用 Lean 4.33.1 编译了五个模块，并用 `leanchecker` 逐个回放。总定理 `three_prime_iff`、前缀定理 `prefix_3573_iff` 及其引用的证明均未使用 `sorryAx`。随附的 TSV 由两次搜索生成，内容相同。Python 标准库复核了表中全部 31 个真因数。

复现时使用上文链接指向的 Formal Conjectures 提交。在该项目的 `lake env` 环境中切换到本目录，执行下列 PowerShell 命令。`$out` 用来存放编译产物。

```powershell
$out = Join-Path ([IO.Path]::GetTempPath()) 'a067599-three-olean'
New-Item -ItemType Directory -Force -Path $out | Out-Null
$env:LEAN_PATH = "$out;$env:LEAN_PATH"
foreach ($m in @('ThreePrime', 'ThreePrimeChecks', 'ThreePrimeGrid', 'ThreePrimeFamily', 'ThreePrimeTail')) {
    lean -j 1 -o "$out\$m.olean" "$m.lean"
    if ($LASTEXITCODE -ne 0) { throw "$m 编译失败" }
    leanchecker --verbose $m
    if ($LASTEXITCODE -ne 0) { throw "$m 内核回放失败" }
}
```

数值搜索使用支持 128 位整数的 GCC 或 Clang、Python 3、`gmpy2` 和 `python-flint`。生成的 TSV 包含每个整数候选的五个参数和一个真因数。

```sh
g++ -O3 -std=c++17 three_prime_lengths.cpp -o three-lengths
./three-lengths 222222 16384 > lengths.txt
python three_prime_search.py 100000 --lengths-file lengths.txt --certificates reproduced.tsv --total-digits 24
python three_prime_search.py --verify three-prime-certificates.tsv
```
