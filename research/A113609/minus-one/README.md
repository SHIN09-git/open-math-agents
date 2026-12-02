# A113609 中满足 $p\equiv-1\pmod{8(2^{64}-1)}$ 的较小质底数

写 $p^a+2=r^b$，其中 $p,r$ 为质数，$a,b\ge2$。令 $M=2^{64}-1$，$W=8M$。此前的 32 个余数类都没有处理 $p\equiv-1\pmod W$ 的质数。这次证明了该类中一个明确的等差数列至多有有限个例外，因而排除了无穷多个质底数。另用类数和最小佩尔解排除了这个等差数列之外的一个 40 位质数。整个模 $W$ 余 $-1$ 的类仍待判定。[原题](https://lefttosolve.com/p/OeisA113609.conjecture) · [此前的 32 个余数类](../class-pell/README.md)

## 一个至多有有限个例外的等差数列

在 $p\equiv-1\pmod W$ 之外，只加表中对 $p$ 的五个条件。中国剩余定理将它们合成 $p\equiv R\pmod L$，其中
$$R=123089985564278380932255603119,\qquad L=211278323889415190112355134120.$$
$\gcd(R,L)=1$，所以其中有任意大的质数。先前关于较小数为平方的分类给出 $p>25$ 时 $a$ 为奇数。[平方分支](../general-gap/README.md#指数有一边是偶数时) · [合并后的余数与模数](FiveModuli.lean)

先看奇数 $b$。因 $p\equiv-1\pmod{17}$，有 $r^b\equiv1\pmod{17}$。非零剩余的群阶是 16，与 $b$ 互素，故 $r\equiv1\pmod{17}$。表中任何一行若适用，就有 $q\mid p^a+2$，迫使 $r=q$，而五个 $q$ 均不满足 $q\equiv1\pmod{17}$。

| $a$ 的余数条件 | 辅助质数 $q$ | 要求的 $p\bmod q$ |
| --- | ---: | ---: |
| $a\equiv1\pmod6$ | 7 | 5 |
| $a\equiv5\pmod{12}$ | 13 | 7 |
| $a\equiv11\pmod{24}$ | 241 | 121 |
| $a\equiv23\pmod{48}$ | 97 | 49 |
| $a\equiv47\pmod{48}$ | 673 | 336 |

五行恰好覆盖奇数且不被 3 整除的 $a$。例如第一行用的是 $5^1+2\equiv0\pmod7$ 与 $5^6\equiv1\pmod7$。其余指数归到周期 48 的表，Lean 直接检查全部余数。于是每个 $b$ 为奇数的假设解都满足 $3\mid a$。又因 $\gcd(a,b)=1$，$b$ 为至少 5 的奇数。写 $X=p^{a/3}\ge p$，余下一个与 $p$ 无关的方程，
$$X^3+2=r^b.$$

Bérczes、Evertse 和 Győry 的定理 2.3 给出 $b$ 的绝对上界，定理 2.1 给出固定 $b$ 时 $\log X$ 的上界。这里取 $K=\mathbb Q$，$S=\{\infty\}$，多项式 $f(T)=T^3+2$ 的判别式为 $-108$，右端幂的系数为 1，论文的 $\widehat h=\log 2$。$r>1$ 保证它既非零也非单位根。代入两式可取
$$E=90^{120}2^{33},\qquad H(m)=18^{378m^3}\,2^{216m^2},\qquad C=3^{H(E)}.$$
具体地，$b\le E$ 且 $\log X\le H(b)$，于是 $p\le X\le C$。这就排除了数列中 $p>C$ 时的奇数 $b$。[Bérczes、Evertse、Győry，定理 2.1、2.3](https://arxiv.org/pdf/1301.7168#page=4)

若 $b$ 为偶数，取 $Z=r^{b/2}$，则 $Z^2-2=p^a$，且 $a\ge3$。在同两条定理中改取 $f(T)=T^2-2$，其判别式为 8，仍有 $\widehat h=\log2$。定理 2.1 同时给出方程两边底数的高度界，故可直接约束右边的 $p$。代入得
$$a\le40^{80}2^{22}\le E,\qquad \log p\le12^{112a^3}2^{64a^2}\le H(a).$$
因此偶数分支也有 $p\le C$，而且这一步对任何 $p>25$ 的较小质底数都适用。综上，上述等差数列中 **每个超过 $C$ 的质数都被排除**。$C$ 远大于实际可逐一检查的范围，这一证明没有逐个判定数列中 $p\le C$ 的质数。[两组文献估计到无穷排除的 Lean 定理](FiveModuli.lean)

另有一个不依赖高度界的佩尔检验。若 $p\equiv1\pmod{19}$，偶数 $b$ 需要 $r^b\equiv3\pmod{19}$，而 3 是二次非剩余。对应的最小佩尔解应有 $x=p^a+1\equiv2\pmod{19}$，代入 $x^2-py^2=1$ 也得到同一矛盾。将模 19 的条件加在五个余数上，会得到更窄的数列，在其中排除偶数 $b$ 可以包括 $p\le C$ 的情形。[同余与佩尔坐标的 Lean 证明](MinusOneCover.lean)

## 用类数和佩尔解选模数

单个底数可以利用更具体的信息。此前的类数判据给出 $2b\mid h(-8p)$。对任意奇质数 $\ell\mid b$，有以下缩小指数范围的规则，
$$\ell\mid p+1\quad\Longrightarrow\quad \ell^2\mid p+1.$$
事实上令 $z=r^{b/\ell}$。由 $a$ 为奇数可知 $z^\ell=p^a+2\equiv1\pmod\ell$，费马小定理给出 $z\equiv1\pmod\ell$。因此 $\ell^2\mid z^\ell-1=p^a+1$。又因 $\ell\nmid a$，奇质数的指数提升公式给出 $v_\ell(p^a+1)=v_\ell(p+1)$。所以当 $\ell$ 在 $p+1$ 中恰出现一次时，模 $\ell^2$ 就能排除所有含这个因子的 $b$。[类数判据的理想分解与整数证明](../general-gap/README.md#任意较小质底数所强制的类数因子) · [指数提升的 Lean 证明](AdaptivePell.lean)

取
$$T=65039542448371653749,\qquad P=T^2-2=4230142081893538212272225801613145754999.$$
$P+1=28664557719445804625\, W$，且 $P\equiv6\pmod7$，故这个质数需要单独处理。方程 $x^2-Py^2=1$ 的最小正解恰为 $(P+1,T)$。直接代入即得等式。若 $0<y<T$，则
$$(Ty-1)^2 < Py^2+1 < (Ty)^2,$$
中间没有平方数。因此最小分母为 $T<P$。此前的佩尔定理要求当 $b$ 是偶数时，每个正解的分母都被 $P$ 整除，故排除 $2\mid b$。[素性与最小佩尔解](FixedMinusOne.lean) · [佩尔整除定理](../general-gap/GapStructure.lean)

**给类数夹出一个足够窄的范围。** 令 $\theta=\sqrt{-2P}$。理想 $I=(11,4+\theta)$ 的类的阶恰为
$$D=54126734555396878100=2^2\cdot5^2\cdot11^2\cdot17\cdot157\cdot1289\cdot10501\cdot123821.$$
整数证书检验 $I^D$ 的约化型为主类，同时对上式的每个不同质因子 $\ell$ 检验 $I^{D/\ell}$ 的约化型均非主类。因此 $D\mid h(-8P)$。所需计算只有 9 次二进制乘幂。PARI 的 **qfbpow** 独立复算了这九个约化型，所得代表逐项一致。证书用整数对 $(A,u)$ 表示理想 $(A,u+\theta)$，对应型 $[A,2u,(u^2+2P)/A]$。将两个理想 $(A,u)$、$(B,v)$ 相乘时，四个生成元在基 $1,\theta$ 下为 $(AB,0),(Av,A),(Bu,B),(uv-2P,u+v)$。各坐标都被 $g=\gcd(A,B,u+v)$ 整除。除以 $g$ 后得到同一类的整理想，范数为 $AB/g^2$。用贝祖等式得到第二坐标为 1 的生成元，随后将型约化。主类的代表为 $(1,0)$。[可运行的整数证书](check_forms.py) · [二次型约化与唯一代表](https://wstein.org/edu/124/lectures/lecture23/lecture23.pdf) · [理想与二次型](https://math.stanford.edu/~conrad/154Page/handouts/picgroup.pdf)

设 $B=\lfloor\sqrt{8P/3}\rfloor=106209128068398317082$。每个约化型的首项系数 $A\le B<P$。给定 $A$，系数 $u$ 必须满足 $u^2\equiv-2P\pmod A$。约化条件和边界约定使每个根至多给出一个型。若奇质数 $q\mid A$，则 $q\nmid2P$，每个根都是单根，模 $q^e$ 至多有两个根。模 2 只有一个根，模 4 无根。中国剩余定理遂给出根数至多为 $\tau(A)$，其中 $\tau$ 表示正约数个数。故
$$h(-8P)\le\sum_{A\le B}\tau(A)=\sum_{i\le B}\lfloor B/i\rfloor\le67B.$$
最后一步按 $2^k\le i<2^{k+1}$ 分段，$B$ 的二进制位数为 67，每段贡献至多 $B$。写 $h(-8P)=Dj$，便有 $1\le j\le\lfloor67B/D\rfloor=131$。这个范围足以检验候选，毋须知道精确类数。

**逐项排除 $b$ 的质因子。** $2b\mid Dj$ 只给 $\ell\mid b$ 留下 36 个质数，即不超过 131 的 32 个质数，再加 $157,1289,10501,123821$。上面的佩尔解排除 2，模 $\ell^2$ 的规则排除 $3,7,17,73$。其余 31 个用 48 行同余数据排除。每行取辅助质数 $q=k\ell+1$ 和模 $q$ 的 $k$ 阶元 $w$。如果 $\ell\mid b$，那么 $r^b$ 只能是 $0,1,w,\ldots,w^{k-1}$ 之一。保留 0 同时涵盖 $q=r$。对每个可能值 $t$ 置 $z=t-2$。选 $e$ 使 $(P^e)^2=1$，则 $a$ 为奇数要求 $z^e=P^e$。如果仍有余数通过，就选 $v$ 使 $P^v$ 的阶恰为 $\ell$。由 $z^v=(P^v)^a$ 得到一列允许的 $a\bmod\ell$。同一 $\ell$ 的一至两行取交集，结果为空或只余 0。余 0 与 $\gcd(a,b)=1$ 矛盾。

例如 $\ell=123821$ 时，模 $1485853$ 只留下 $4295,9178,24633,110790$ 四个余数。模 $2476421$ 留下的 14 个余数与这四个全不相交。较小的 $\ell=5$ 只需模 181，一行就排尽。这样排除了 $P$ 的所有指数。要重建这张表，对每个剩余的 $\ell$ 枚举 $2\le k\le36$ 的偶数，只保留 $q=k\ell+1$ 为质数的情形。令 $d$ 为 $P$ 模 $q$ 的乘法阶，取 $e=d/\gcd(d,2)$。若 $\ell\mid d$，就取 $v=d/\ell$。在允许的非零指数余数交集为空的单行或两行中，选 $k$ 之和最小的一组。重建程序生成的全部数据与 Lean 文件逐项一致。[重建辅助模数的程序](find_moduli.py) · [48 行数据、Lucas 素性证书与最终推论](FixedMinusOne.lean) · [每行有效的群论证明](AdaptivePell.lean)

## Lean 验证与复现

无穷子族的同余归约、狄利克雷无穷性，以及从文献估计推出无穷排除的步骤，均已写入 Lean。论文的两个定理分别用于二次和三次多项式，这两组估计以显式假设传入。固定质数部分，Lean 验证了 $P$ 的素性、最小佩尔解、模素数平方的判据、全部 48 行，以及从 $\exists j,\ 1\le j\le131,\ 2b\mid Dj$ 导出矛盾的定理。这个关于 $j$ 的输入由上面的类数证明、整数证书和前稿的理想分解提供。[Lean 证明和整数证书的核验记录](verification.txt)

Lean 版本为 4.33.1，mathlib 提交为 **0df444a360eaa60ab8c11dca51a86af692955474**。先按前稿命令编译 **OriginalTarget** 和 **PrimeCover**，沿用同一 **objects** 和 **LEAN_PATH**，再运行以下命令。[依赖与构建命令](../class-pell/README.md#复现)

~~~sh
set -e
for m in MinusOneCover FiveModuli AdaptivePell FixedMinusOne; do
  lean -j1 --root="$notes/minus-one" -o "$objects/$m.olean" "$notes/minus-one/$m.lean"
  leanchecker --verbose "$m"
done
python3 "$notes/minus-one/check_forms.py"
python3 -B "$notes/minus-one/find_moduli.py"
~~~

对整个 $p\equiv-1\pmod W$，尚缺的是覆盖任意剩余 $p$ 的论证。偶数 $b$ 已有对所有 $p$ 统一的有效上界。下一步可集中在奇数 $b$，寻找不同的辅助质数，迫使 $a$ 被一个预先给定的有限集合中的某个质数 $d$ 整除。每一个这样的 $d$ 都会给出固定多项式 $X^d+2$，因而可沿用同一套有效界。

后续找到七个与本篇模数互素的辅助质数，能迫使 $3\mid a$ 或 $5\mid a$。它们还可从上底数一侧直接限制 $b$。[新余数类、底数对排除与验证记录](../odd-upper/README.md)
