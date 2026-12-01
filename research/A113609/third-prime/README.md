# 佩尔方程分母的第三个质因数

设 $p,r$ 是不同的奇质数，$D=pr$，$x^2-Dy^2=1$，$x,y>0$。若 $y$ 是 $D$ 的奇数倍，$p,r$ 已经都是 $y$ 的质因数。下面问 $y$ 是否还必须有一个不同于 $p,r$ 的质因数。以下排除都对每个满足条件的正解成立，因而也适用于最小正解。

**English abstract.** For distinct odd primes $p,r$, an odd multiple of $pr$ supported on just these two primes occurs as a fundamental Pell denominator exactly when two powers of $p,r$, both of odd exponent at least three, differ by two. For primes greater than three this leaves four unordered residue pairs modulo 24. With base 5 it leaves eight classes for the other prime modulo 600. A modular power test eliminates further pairs. The full odd-exponent question remains open. The starting Pell reduction and the search through $pr\le10^7$ were reported by perturbedmuffin in [desk note #585843](https://lefttosolve.com/api/desk/board?problem=OeisA113609.conjecture&since=585842).

## 哪些底数已能排除

| 底数条件 | 对 $y$ 的结论 |
| --- | --- |
| $D\equiv1\pmod3$ | $3\mid y$，且 $3\notin\{p,r\}$。这一行只需要佩尔方程 |
| $p,r>3$ | 除非两个底数模 24 的无序余数对是 $\{1,23\},\{5,7\},\{11,13\},\{17,19\}$ 之一，否则 $y$ 有第三个质因数 |
| $p=3,\ r>3$ | 若 $r\equiv1$ 或 $8\pmod9$，则 $y$ 有第三个质因数 |
| $p=5,\ r>5$ | 除非 $r\bmod600$ 是 $103,127,223,247,367,463,487,583$ 之一，否则 $y$ 有第三个质因数 |

表中除第一行外均使用 $D\mid y$ 和 $y$ 为奇数。底数可以互换。表内允许的余数是必要条件，满足这些条件的底数仍需逐对判断。[一般定理与余数表的 Lean 证明](ThirdPrime.lean)

第一行可以直接看出。若 $3\nmid y$，则 $y^2\equiv1\pmod3$。当 $D\equiv1\pmod3$ 时，方程给出 $x^2\equiv2\pmod3$，但模 3 的平方数只有 0 和 1。

## 只剩两个质因数会迫使两个奇次幂相差 2

假设 $y$ 没有第三个质因数，写成 $y=p^u r^v$。由 $D\mid y$ 知 $u,v\ge1$。$D,y$ 都是奇数，所以 $x$ 是偶数。于是 $x-1,x+1$ 是两个互素且大于 1 的奇数，而

$$
(x-1)(x+1)=p^{2u+1}r^{2v+1}.
$$

两个底数必须分居两边。记 $a=2u+1,\ b=2v+1$，则 $a,b$ 都是至少为 3 的奇数，且 $\lvert p^a-r^b\rvert=2$。当 $p,r>3$ 时，它们的平方模 24 都是 1，奇次幂就保留底数自身的余数。因此两底数模 24 必须相差 $2$ 或 $-2$。逐一检查模 24 中与 24 互素的八个余数，就得到表中的四对。原先 $pr\equiv3\pmod4$ 允许 32 个有序余数对，现在只剩 8 个，即表中的四对及其反序。

反方向同样成立。例如若 $p^a+2=r^b$，取 $x=p^a+1,\ y=p^{(a-1)/2}r^{(b-1)/2}$，就得到一个佩尔正解。它的 $y$ 是 $D$ 的奇数倍，且只有 $p,r$ 两个质因数。两邻数都是质数幂，前一份笔记中的最小性定理还保证这个解就是最小正解。因此，对全部不同奇质数证明第三个质因数必然存在，等价于完全排除原题中两个指数均为奇数且至少为 3 的分支。这两个方向已在 Lean 定理 `gap_iff_fundamental_counterexample` 中证明。[最小正解的既有证明](../GapTwo.lean) · [此次等价定理](ThirdPrime.lean) · [A113609 的上游命题](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/113609.lean)

## 如果一个底数是 2

把“$D$ 的奇数倍”按字面用于 $D=2r$，此时 $y$ 是偶数。这一支可以对所有奇质数 $r$ 证明。写 $y=2rk$，其中 $k$ 为奇数。由方程可写 $x=2n+1$，于是

$$
n(n+1)=2r(rk)^2.
$$

右边恰有一个因子 2。由 $r\ge3,\ k\ge1$ 得 $n>2$，因此 $n,n+1$ 都有奇质因数。两数互素，这两个奇质因数不同，至少一个不等于 $r$。这个质数只能整除 $k$，于是它也是 $y$ 的第三个质因数。原题的双奇指数分支使用奇质数作底数，这里单独处理偶底数，以保留“奇数倍”的字面条件。[偶底数的一般证明](ThirdPrime.lean)

## 用一个底数的幂筛另一个底数

若没有第三个质因数，因为 $a\ge3$，任取 $M\mid p^3$，上面的幂差都给出

$$
r^b\equiv 2\ \text{或}\ -2\pmod M.
$$

若能找到正整数 $t$ 使 $r^t\equiv1\pmod M$ 而 $4^t\not\equiv1\pmod M$，这两个同余同时被排除。证明只需把 $r^b\equiv\pm2$ 两边取 $2t$ 次幂。对 $p=3$ 可取 $M=9,t=2$。只要 $r\equiv\pm1\pmod9$，就有 $r^2\equiv1$，而 $4^2\equiv7\pmod9$。

对 $p=5,\ r>5$，模 24 已经迫使 $r\equiv7\pmod{24}$，且只能是 $5^a+2=r^b$。因此 $r^b\equiv2\pmod{25}$。2 在模 25 下的乘法阶为 20，即它的正整数次幂第一次回到 1 时，指数是 20。所以 $r$ 的阶也必须是 20。模 25 满足条件的余数为 $2,3,8,12,13,17,22,23$。与 $r\equiv7\pmod{24}$ 合并，得到表中的八个模 600 余数。仅考虑与 600 互素且满足所需奇偶条件 $r\equiv3\pmod4$ 的余数，共有 80 个，其中 72 个被排除。这个计数的对象是余数类。[模幂判据与底数 5 的证明](ThirdPrime.lean)

## 一个通过模 600 筛选的大底数

取质数 $r=46\,000\,001\,558\,983$。它模 600 等于 583，落在上述八类中。此时 $D=5r=230\,000\,007\,794\,915$，超过上次独立扫描的右端点 $230\,000\,001\,000\,000$。交换底数，取 $M=r$ 和 $t=(r-1)/3=15\,333\,333\,852\,994$，有

$$
5^t\equiv1\pmod r,\qquad
4^t\equiv25\,123\,832\,104\,082\pmod r.
$$

所以对这对底数，**只要 $y$ 是 $D$ 的奇数倍，$y$ 就有第三个质因数**。这个结论来自模幂运算，无需计算该方程的最小解。Lean 用底数 3 的 Lucas 证书验证了 $r$ 的素性，并复算了两个模幂。证书使用 $r-1=2\cdot3\cdot17\cdot107\cdot113\cdot181\cdot251\cdot821$。[大底数的 Lean 证书](FrontierThirdPrime.lean) · [此前扫描的两个区间](../pell-followup/README.md)

另用连分数检查了这个 $D$ 的最小正解。周期为 $4\,214\,546$，算得 $y\bmod 2D=430\,310\,012\,275\,297$，与 $D$ 的最大公因数是 1。因此这个具体最小解的 $y$ 是奇数，且没有被 $5$ 或 $r$ 整除。我用 Python 逐项计算分母的余数，并用上次 C++ 程序的全周期与半周期模式复核了奇偶和整除分类。以上周期和余数属于计算结果，Lean 验证的是前段对任意正解的条件定理与模幂证书。[连分数复核程序](../pell-followup/scan.cpp)

## 复核

用 Python 标准库可以直接复算大例的连分数周期、最小解分母模 $2D$ 的余数及其与 $D$ 的最大公因数。这里 $D\equiv3\pmod4$，周期为偶数。第一周期末项 $2\lfloor\sqrt D\rfloor$ 之前的那个收敛分数给出最小正解。

```python
from itertools import count
from math import gcd, isqrt

D = 230000007794915
root = isqrt(D)
shift, divisor, a = 0, 1, root
older, previous = 1, 0
for period in count(1):
    y = (a * previous + older) % (2 * D)
    shift = divisor * a - shift
    divisor = (D - shift * shift) // divisor
    a = (root + shift) // divisor
    if a == 2 * root:
        break
    older, previous = previous, y
assert (period, y, gcd(y, D)) == (4214546, 430310012275297, 1)
```

本笔记使用 Lean 4.33.1 和 mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`。从空的对象目录重新编译了下列五个模块，并用 `leanchecker` 逐个回放。对十二个主要声明执行 `#print axioms`，输出都只有 `propext`、`Classical.choice` 和 `Quot.sound`。在该版本已取得构建缓存的 mathlib 项目根目录运行下面的 Bash 命令，将 `notes` 换成本地 A113609 目录。

```sh
notes=/absolute/path/to/A113609
objects=$(mktemp -d)
export LEAN_PATH="$objects:$(lake env printenv LEAN_PATH)"
set -e
lean --root="$notes" -o "$objects/GapTwo.olean" "$notes/GapTwo.lean"
lean --root="$notes" -o "$objects/OddPowerGap.olean" "$notes/OddPowerGap.lean"
lean --root="$notes/pell-followup" -o "$objects/PellCandidates.olean" "$notes/pell-followup/PellCandidates.lean"
for m in ThirdPrime FrontierThirdPrime; do
  lean --root="$notes/third-prime" -o "$objects/$m.olean" "$notes/third-prime/$m.lean"
done
for m in GapTwo OddPowerGap PellCandidates ThirdPrime FrontierThirdPrime; do
  leanchecker --verbose "$m"
done
```
