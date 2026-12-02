# A113609 中的大商与乘法阶

设 $p,r$ 为质数，$a,b\ge2$，$p^a+2=r^b$。沿用前稿的 $K=11896816755526119775342820652038326727542920$，取 $p\equiv-1$、$r\equiv1\pmod K$，且
$$
p+1=(r-1)t,\qquad t>25\cdot10^{36}.
$$
这里 $b$ 是奇数。前稿已证明这个范围内的 $a$ 必为奇数，且 $\gcd(a,b)=1$。记 $h(-8p)$ 为虚二次域 $\mathbb Q(\sqrt{-2p})$ 的类数。[原题](https://lefttosolve.com/p/OeisA113609.conjecture) · [共同模数和商下界](../mirror/README.md) · [类数整除的来源](../general-gap/README.md)

**若这个大商分支存在解，$r$ 模 $p+1$ 的阶必须是至少 5 的奇数。** 阶为 3 时，模 $(p+1)^2$ 的提升排除全部奇数指数。单凭乘法阶与类数整除，还不足以作出这一排除。 固定同一个下质底数和同一个 92 位商因子，取两个不同的上质底数，一组在两项检验下留下 $b=3$，另一组由这两项检验排除所有指数。另一方面，有任意大的质因子 $q$，每个这样的 $q$ 都对应无穷多个可以排除的质底数 $p$。对通过初筛的固定底数对，再看模 $(p+1)^2$ 的同余，至多留下一个互素的指数对。

## 同时通过两项检验的例子

写 $m=p+1$，$D=\operatorname{ord}_{m}(r)$。原方程给出 $r^b\equiv1\pmod m$，所以 $D\mid b$。当 $r$ 与 $m$ 互素时，$1<r<m$ 保证 $D>1$。于是存在奇数 $b\ge2$ 同时满足 $r^b\equiv1\pmod m$ 和 $2b\mid h(-8p)$，当且仅当 $D$ 为奇数且 $2D\mid h(-8p)$。充分性直接取 $b=D$。若不互素，任何正次幂都不能模 $m$ 余 1。[等价判据](QuotientLocal.lean)

取
$$
\begin{aligned}
R&=741K+1=8815541215844854753529030103160400105109303721,\\
P&=R^3-2,\qquad Q=(R^2+R+1)/3.
\end{aligned}
$$
$R,P,Q$ 分别是 46、138、92 位质数。$P+1=(R-1)3Q$，$Q$ 在商中恰好出现一次，$R$ 模 $P+1$ 和模 $Q$ 的阶都是 3。[54 行 Lucas 素性证书](WitnessPrimes.lean) · [余数、乘法阶和指数排除](CubicQuotients.lean)

这里能直接证明 $6\mid h(-8P)$，无需计算整个类数。令 $\theta^2=-2P$，$\beta=2+\theta$，$\alpha=2-P+2\theta=\beta^2/2$。$-2P$ 无平方因子且模 4 余 2，所以整数环是 $\mathbb Z[\theta]$，判别式为 $-8P$。在这个环中取
$$
I=(R^3,\beta),\qquad J=(R^2,\beta).
$$
直接乘理想得到 $I^2=J^3=(\alpha)$。两者均非主理想。若其中之一由 $z$ 生成，则 $z^n u=\alpha$，其中 $u$ 是单位，$n$ 为 2 或 3。因 $N(\alpha)=R^6$，$N(u)=1$，故 $N(z)$ 分别为 $R^3$、$R^2$，均小于 $2P$。范数 $N(x+y\theta)=x^2+2Py^2$ 迫使 $z$ 和 $u$ 的 $\theta$ 系数都为零，与 $\alpha$ 的系数为 2 矛盾。因此两理想类的阶恰为 2、3，乘积的阶恰为 6。Lean 在 mathlib 的理想类群中完成这一构造。PARI 另用判别式 $-8P$ 的二次型 $[R,4,2R^2]$ 验证了 6 阶元素。[理想等式和类群证明](ClassWitness.lean) · [独立二次型证书](cubic_forms.gp) · [虚二次域类群与二次型](https://math.stanford.edu/~conrad/154Page/handouts/picgroup.pdf)

这对底数的 $b=3$ 只给出 $P+2=R^3$，即 $a=1$。对任何真正的奇指数解，前稿的佩尔定理要求 $PR$ 整除方程 $x^2-PRy^2=1$ 每个正整数解的 $y$。这里 $(x,y)=(P+1,R)$ 已违反该条件，因而这对底数的所有奇数 $b\ge3$ 都已排除。[该例的两个必要条件和佩尔排除](CubicQuotients.lean)

## 同一类数排除了另一对质底数

保留上面的 $P,Q$，只把上底数改成质数 $R'=9K+1$。这时 $t'=247Q$。令
$$
D'=(Q-1)/1064=24346418210607575196291178791144428561564210408549109175920998220803863505896907524603305.
$$
$R'$ 模 $Q$ 和模 $P+1$ 的乘法阶都恰为这个 89 位奇数。Lean 检查了 $R'$ 的 Lucas 素性证书，并在两个模数上分别验证 $(R')^{D'}$ 余 1、对每个质因子 $f\mid D'$ 都有 $(R')^{D'/f}$ 不余 1。所以只检查阶的奇偶性会留下这一组。[素性与精确阶](WitnessPrimes.lean)

这里无须计算类数的精确值。沿用约化正定二次型的上界，取 $B=\lfloor\sqrt{8P/3}\rfloor<P$。每个约化型 $[A,2u,C]$ 满足 $A\le B$ 和 $u^2\equiv-2P\pmod A$。固定 $A$ 后，边界约定使每个根至多给出一个型。对奇质数幂，每个根都是单根，根数至多为 2。模 2 只有一个根，模 4 无根。所以模 $A$ 的根数至多为 $A$ 的正约数个数 $\tau(A)$。按二的幂分段求和得到
$$
h(-8P)\le\sum_{A\le B}\tau(A)=\sum_{i\le B}\lfloor B/i\rfloor
\le 230B < 3.11\cdot10^{71}.
$$
230 是 $B$ 的二进制位数。任何可能的 $b$ 都须满足 $D'\mid b$ 且 $2b\mid h(-8P)$，这要求 $2D'\le h(-8P)$，与上界矛盾。[约化型计数论证](../minus-one/README.md) · [二次型与理想类](https://math.stanford.edu/~conrad/154Page/handouts/picgroup.pdf)

Lean 验证了 $230B<2D'$ 以及由正类数、计数上界和两项整除推出的矛盾。计数上界采用上段书面论证。同一对底数还有一个完全在 Lean 内完成的独立排除。这里 $3\mid D'$、$3\mid R'-1$，而 $3\nmid247Q$，可用下一节的赋值等式排除。[类数排除与独立的无条件证明](CubicQuotients.lean)

## 商含大质因子时的排除

先取整除 $r-1$ 的任意奇质数 $\ell$，用 $v_\ell(n)$ 表示它在 $n$ 中的指数。对 $r^b-1=p^a+1$ 两侧用升幂引理，得到
$$
v_\ell(r-1)+v_\ell(b)
=v_\ell(r-1)+v_\ell(t)+v_\ell(a).
$$
若 $\ell\mid a$，上式会给出 $\ell\mid b$，违反 $\gcd(a,b)=1$。所以 **$\ell\nmid a$ 且 $v_\ell(b)=v_\ell(t)$**。这在 $\ell\nmid t$ 时仍然适用。对任何 $q\mid t$，模 $q$ 的乘法阶必须整除 $b$，所以整除该阶又整除 $r-1$ 的奇质数，也必须整除 $t$。[逐质因子的等式](QuotientLocal.lean)

这个限制排除了如下无穷族。给定任意上界 $B$，用狄利克雷定理取质数 $r>3$，使 $r\equiv1\pmod{K(B+3)!}$。写 $r=3u+1$，取
$$
Q_0=(r^2+r+1)/3=(r-1)(u+1)+1.
$$
它大于 1，且与 $r-1$ 互素。任取质因子 $q\mid Q_0$，则 $q>B+3$，因为所有不超过 $B+3$ 的质数都整除 $r-1$。又因 $r^3\equiv1\pmod q$ 且 $r\not\equiv1\pmod q$，$r$ 模 $q$ 的阶恰好是 3。固定这组 $r,q$，取
$$
t=q(6j+1),\qquad p=(r-1)t-1.
$$
写 $N=(r-1)q$。因 $6\mid N$，$N-1$ 与 $6N$ 互素，所以 $p\equiv N-1\pmod{6N}$ 中有任意大的质数。$q\mid t$ 迫使 $3\mid b$，而 $3\mid r-1$、$3\nmid t$ 迫使 $3\nmid b$。这给每个选定的 $r,q$ 排除了无穷多个实际质数 $p$，商也可任意大。此处对 $b$ 的奇偶性无要求。上节的固定 $R,Q$ 也能代入本族，其商 $3Q$ 与此处的 $Q(6j+1)$ 在因子 3 上恰好有别。[任意大质因子的构造和质数等差数列](CubicQuotients.lean)

### 适用于其他质因子的定量检验

对 $t\ge10^8$，可从前稿的两对数界推出
$$
r<t^2,\qquad p<t^3,\qquad \max(a,b)<L=7563\log t,
$$
其中 $\log$ 是自然对数。取公因数 $g=r-1$，前稿给出 $g^2<2521\max\{(p+1)\log r,g\log p\}$。由 $p<r^t$，右侧的最大项为 $(p+1)\log r$，故 $r-1<2521t\log r$。假若 $r\ge t^2$，取 $u=\sqrt r\ge10^8$，用 $16000\log u+4<u$ 得 $2521t\log r<r/2$，矛盾。现在 $p<t^3$，代入 $a<2521\log r$、$b<2521\log p$ 即得所述指数界。Lean 对这一组定量结论沿用前稿的显式输入 `PaperTwoLogs`，即已发表的定理 4 在不同大质底数上的特例。[论文定理 4](https://irma.math.unistra.fr/~bugeaud/travaux/BBMshortDEF.pdf#page=4) · [前稿的输入](../mirror/TwoLogs.lean) · [商与指数界](QuotientSize.lean)

设奇质数 $q\mid t$。若 $q\ge L$，则 $q\nmid a,b,r-1$。记 $d=\operatorname{ord}_q(r)$，任何解都满足
$$
1<d<L,\quad d\text{ 为奇数},\quad d\mid\gcd(b,q-1),\quad 2d\mid h(-8p),\quad
v_q(r^{q-1}-1)=v_q(t).
$$
最后一个等式来自对 $r^d$ 升幂，分别取指数 $b/d$ 和 $(q-1)/d$。两者均不被 $q$ 整除，故两次得到同一赋值。若 $q^e\parallel t$，用快速模幂算 $r^{q-1}\bmod q^{e+1}$ 就能核查。特别地，$e=1$ 时余 1 即排除，$e\ge2$ 时必须模 $q^e$ 余 1 且模 $q^{e+1}$ 不余 1。[阶、类数与精确赋值的联合判据](PrimeQuotients.lean)

若 $q=2\ell+1$ 且 $q,\ell$ 均为质数，情形更简单。当 $q\mid r-1$ 时有 $q\mid b$。否则，模 $q$ 的非平凡奇数阶迫使 $\ell\mid b$。因此**只要 $q\ge15126\log t+1$，这样的质因子就排除全部奇数 $b$**。特别是，范围内的商 $t$ 自身若为这种质数，这对底数的所有奇数 $b$ 都可排除。无穷族的证明使用上一节的阶 3 构造，无需假设有无穷多个 $2\ell+1$ 型的质数。[安全素因子及商的排除](PrimeQuotients.lean)

## 通过初筛后至多剩一个指数对

固定 $p,r$，设 $D=\operatorname{ord}_{p+1}(r)>0$，写 $b=Dk$、$C=(r^D-1)/(p+1)$。在模 $(p+1)^2$ 下展开 $(-p)^a$ 和 $(r^D)^k$，得到
$$
a\equiv Ck\pmod{p+1}.
$$
只需计算 $r^D\bmod (p+1)^2$ 即可恢复 $C\bmod(p+1)$。又因 $\gcd(a,b)=1$，分数 $a/k$ 已约分。若两组候选 $(a,k)$、$(a',k')$ 都通过该同余，则 $p+1\mid ak'-a'k$。在题设的大商范围内，$a,k,a',k'<L$ 且 $L^2<t\le p+1$，从而 $ak'=a'k$，两组互素分子、分母分别相等。这个“至多一组”是对每个固定底数对而言。要排除整个分支，还需控制哪些底数对能留下这一组，以及它是否满足原等式。[模平方提升和唯一性](OrderLift.lean) · [指数范围内的唯一候选](PrimeQuotients.lean)

## 完整模数上的阶为 3 时，整个分支都可排除

若 $D=\operatorname{ord}_{p+1}(r)=3$，写 $b=3k$。这次模平方提升中的 $C$ 满足
$$
tC=r^2+r+1.
$$
令 $M=\max(a,b)$。在 $t\ge10^{16}$ 时，上面的指数界给出 $M^2<t$。前稿的整数不等式 $(r-1)^2\le\max\{a(p+1),b(r-1)\}$ 给出 $r-1\le Mt$。因 $r\ge100$ 且 $2k\le M$，有
$$
k(r+3)\le 2kMt\le M^2t<t^2,\qquad
r^2+r+1\le(r-1)(r+3).
$$
两式合起来给出 $tkC<(r-1)t^2$，即 $kC<p+1$。又有 $a\le M<t\le p+1$。因此 $a\equiv kC\pmod{p+1}$ 只能是整数等式 $a=kC$。$k$ 同时整除 $a,b$，必有 $k=1$，于是 $b=3$。但 $p>r$，而合格的奇数 $a\ge3$，所以 $p^a+2>r^3$，矛盾。

这一结论排除了整个模 $p+1$ 的阶为 3 的情形，即使 $6\mid h(-8p)$ 也成立。若阶 3 只出现在某个 $q\mid t$ 上，仍应使用前面逐质因子的判据。余下的完整模数上的奇数阶至少为 5，模平方提升对每个固定底数对至多留下一组指数。[阶为 3 的统一排除](CubicOrder.lean)

后续笔记已用模 $(p+1)^3$ 的同余排除阶为 5 的整个分支。对奇数上指数，剩余阶数的下界由 5 提高到 7。[阶为 5 的后续证明](../order-five/README.md)

## 复核

采用 Lean 4.33.1 及与[前稿](../mirror/README.md)相同的 mathlib 和 formal-conjectures 版本。先按前稿说明编译依赖，保留前稿的 `notes`、`objects` 和 `LEAN_PATH`。从该环境运行下面的命令。

```sh
set -e
lean -j1 --root="$notes" -o "$objects/OddPowerGap.olean" "$notes/OddPowerGap.lean"
for m in QuotientLocal QuotientSize WitnessPrimes OrderLift ClassWitness PrimeQuotients CubicQuotients CubicOrder; do
  lean -j1 --root="$notes/quotient" -o "$objects/$m.olean" "$notes/quotient/$m.lean"
  leanchecker --verbose "$m"
done
gp -q "$notes/quotient/cubic_forms.gp"
```

[干净对象目录的编译、内核重放、公理检查和 PARI 核验记录](verification.txt)
