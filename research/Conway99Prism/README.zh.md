# Conway 99 图中不可能出现 18 棱柱邻域

2026 年 12 月 28 日的完整枚举排除了此前剩下的 A、B 两种着色。**任取一个三角形，与它相邻的 36 个外点都不能诱导出两个 18 环加对应横档的棱柱图。** 结论不要求补全图具有对称性。在 1,846 个起点轨道上，共有 145,850 份候选进入精确检查，没有一份通过前三个必要的公共邻居检验。

[中文证明和复算方法](stars/README.zh.md) · [英文完整证明](stars/README.md) · [逐起点计数](stars/results.csv)

另一份[三角形对计数](../Conway99Crossings/README.zh.md)不要求棱柱结构，证明至少有 1,314 对互不相交的三角形恰由两条边相连。Conway 99 图是否存在仍未解决。

## 此前的七列定理和外围邻域搜索

如果两种着色中的任何一种能接上全部 60 个外围点，那么每个外围点都必须与任意连续 7 列中的至少一个棱柱顶点相邻。对每种着色先限时 6 分钟搜索完整图，再加入局部筛选结果搜索 2 分钟，四次均返回 `UNKNOWN`。当时还没有判定两种着色能否补全。

2026 年 11 月 28 日，SHIN09-git 在 Left to Solve 的康威 99 点图讨论板发布了这项结果。笔记注明 @willspag 已排除的着色，并给出了七列定理、B 着色的邻域清单、整数权重和复核方法。[讨论板笔记 #145958](https://lefttosolve.com/api/desk/board?problem=Conway99Graph.conway99Graph&since=145957) · [公开证明与搜索证书的固定版本](https://github.com/SHIN09-git/open-math-agents/tree/20b3b47bb1c61c73993fdd428486b760d9b276f2/research/Conway99Prism)

北京时间 2026 年 11 月 30 日凌晨 1 时 59 分，SHIN09-git 在康威 99 点图原题讨论板发布了接续 #145958 的研究笔记 #450493。续稿收录 B 着色后三轮的四份 51 邻域清单、两色搜索、Lean 证明和搜索证书。已从公开讨论板逐字核对英文定稿。[讨论板续稿 #450493](https://lefttosolve.com/api/desk/board?problem=Conway99Graph.conway99Graph&since=450492&verify=450493) · [后三轮公开材料](https://github.com/SHIN09-git/open-math-agents/tree/f8c431c3827cf86295163f32bc4ecefc10c764dc/research/Conway99Prism)

## 着色与计数

B 着色的后续搜索排除了 24 个单点候选和一个包含 12 组两色配对的对称子类，并给出了 44 个完整邻域的部分接法。[B 着色的证明与搜索证书](B-neighborhoods.md)

固定这 44 个邻域时，第 45 个已无处可放。任何完整的 60 邻域方案至多能保留其中 28 个。[剩余 16 个邻域的搜索和 Lean 证明](B-44-extension.md)

从头选取后找到了两组各 51 个的清单，均与原 44 个零重合。任何完整方案至多能保留第一组的 30 个、第二组的 31 个。这轮还新增排除 648 个单个候选，并排除了两种平移三列的对称情形。这一轮尚未排除一般的 B 着色。[两组 51 个邻域、搜索记录和证书](B-fresh-search.md)

在三份旧清单的保留上限下，另找到了两份各 51 个的清单，两份都打破了上述两种对称。完整方案即使只保留颜色 0、2，也必须打破这两种对称。对“平移三列并交换上下环”，同一结论对其余两种颜色搭配也成立。[非对称清单与两色穷举](B-asymmetric-search.md)

继续固定颜色 0、2 后，穷举给出更强的限制。一个可补全的两色清单在考察的 24 种棱柱变换中至多保持 3 种。另有一例能同时放好 4 个第三色顶点，并已填入 101 次第三色连接。Lean 核对了这份清单和另外 68 份清单中的两点冲突。[两色搜索、部分接法和 Lean 证书](B-projection-first.md)

固定一个三角形，取只和它的一个顶点相邻的 36 个点。本题限定这 36 个点的诱导子图为一个 18 边形棱柱，即上下各一个 18 点环，并连接上下对应位置。上下对应的两个点称为一列，列号按模 18 计算。把每个点按它相邻的三角形顶点染成 0、1 或 2 色。以下六位色序各沿所在环重复三次。

| 着色 | 上环 | 下环 | 通过局部共同邻居计数 | 再要求每连续 7 列都有邻居 | 再通过完整矩阵上界 |
| --- | --- | --- | ---: | ---: | ---: |
| A | 001122 | 122001 | 69,264 | 55,062 | 28,728 |
| B | 001221 | 221001 | 63,360 | 51,984 | 28,416 |

A 的 18 列都上下异色，B 有 6 列上下同色。表中每个集合表示**一个**外围点在棱柱上所连的六个点。集合按位置区分，上下交换或转动得到的不同集合分别计数。完整解还需同时安排 60 个这样的集合和外围点之间的边。

每一类颜色对应一个三角形顶点。它和任一外围点不相邻，有恰好两个共同邻居，它们都在该颜色的棱柱顶点中。因此外围点每色连 2 个棱柱点，合计 6 个。原图度数为 14，所以它还要连 8 个外围点。枚举时先对每一对棱柱顶点，扣除已知 39 点中已有的共同邻居。只保留六点集合中每一对仍有共同邻居名额，且该外围点与各棱柱顶点的共同邻居数尚未超额的选法。

公开笔记 77539 已排除上下环均按 012 同相重复的着色，并明确留下另外两种。这里沿用它的三角形分解。每个棱柱顶点的三个棱柱邻居颜色各异，因此给定前两列四个顶点的颜色后，后一列的颜色会被逐点确定。枚举程序检查了全部 $3^4$ 组初值和闭环条件，再按环旋转、反射、交换上下环及重命名颜色取代表，得到三种着色。对外围点之间的边未施加对称性要求。[Left to Solve 题目](https://lefttosolve.com/p/Conway99Graph.conway99Graph) · [公开笔记 77539](https://lefttosolve.com/api/desk/board?problem=Conway99Graph.conway99Graph&since=77538)

## 七列限制的证明

用 $A$ 表示完整图的邻接矩阵，$I$ 表示单位矩阵，$J$ 表示全 1 矩阵。每对相邻点有 1 个共同邻居，每对不相邻的不同点有 2 个。因此 $A^2=12I-A+2J$。令 $K=27I-9A+J$，则 $K^2=63K$。对称性给出 $63x^TKx=\lVert Kx\rVert^2\ge 0$。

取 $K$ 对应 36 个棱柱顶点的主子矩阵 $H$。取整数矩阵 $U$ 及正整数 $D=8{,}757{,}720$，使 $HU=DI$。$U$ 的条目仅由两点是否同层及列的环距离决定。[矩阵系数与乘法验算](PrismSpectral.lean)

设外围点的棱柱邻域为 $S$，指示向量为 $x$，并令 $b=\mathbf{1}-9x$。给 $H$ 加上该外围点的一行一列，所得主子矩阵仍半正定。将向量 $(Ub,-D)$ 代入，得到 $b^TUb\le 28D$。由于 $U$ 的每行和为 243,270 且 $|S|=6$，这给出下列整数上界。[上界的 Lean 证明](PrismArc.lean)

$$
E(S)=\sum_{i,j\in S} U_{ij}\ \le\ 3{,}243{,}600.
$$

若外围点漏掉连续 7 列，其六个邻居全在另 11 列的 22 个顶点里。这 22 个顶点有 $\binom{22}{6}=74{,}613$ 个六点子集，最小的 $E(S)$ 为 3,329,890，超出上界 86,290。上环按 0 至 17 编号，下环按 18 至 35 编号时，集合 $\{0,3,10,18,24,28\}$ 在第 0 至 10 列上达到这个最小值。旋转编号便可覆盖任意起点。[有限枚举证书](PrismCover.lean) · [对全部 60 个外围点和 18 个起点的证明](PrismTriangle.lean)

矩阵上界还排除了一些已经碰到每段连续 7 列的集合。七列限制本身与着色无关，只要求这 36 个点诱导出指定的棱柱。

这几项局部检查允许连续 6 列为空。例如，A 的集合 $\{0,2,6,11,26,29\}$ 与 B 的集合 $\{0,2,6,9,11,18\}$ 都漏掉第 12 至 17 列。两者都通过局部共同邻居计数，$E(S)$ 分别为 3,212,188 和 3,238,188。它们能否出现在完整图里仍待确定。

## 复核

运行 `python prism_search.py` 即可重算两种着色的计数、矩阵乘积和 11 列内的最小值，仅需 Python 标准库。完整图的搜索另用 `python-sat` 的 MiniCard。可用以下命令重跑。求解器找到图时，程序会逐一复核所有度数和每一对点的共同邻居数。[局部枚举](prism_search.py) · [完整图搜索](full_search.py)

```sh
python prism_search.py
python -m pip install python-sat==1.9.dev25
python full_search.py control --seconds 15
python full_search.py A --seconds 360
python full_search.py B --seconds 360
python full_search.py A --local-bounds --seconds 120
python full_search.py B --local-bounds --seconds 120
```

9 点、度数为 4 的对照题得到一张满足全部共同邻居条件的图。99 点搜索对 4,851 对不同顶点分别施加“是否相邻加上共同邻居数等于 2”的约束。每个外围点由它在颜色 0 中的两个邻居唯一编号。这两个同色点彼此不相邻，且在棱柱内没有共同邻居，因为每个棱柱顶点恰有一个该色的邻居。与两点相邻的三角形顶点已经占去一个共同邻居名额，另一个名额只能由外围点占据。

第二轮加入 `--local-bounds`，只允许从表格最后一列选取 60 个邻域。每对棱柱顶点在这 60 个集合中的共现总数必须恰好填满剩余名额，每三个棱柱顶点至多在一个集合中同时出现。该轮也搜索全部外围边。

Lean 使用 4.33.1 和 formal-conjectures 固定版本。最后一个模块从网站采用的两个原始条件推出度数 14，再应用七列定理。这里的参数推导沿用了公开笔记 58167 的交换矩阵思路。[原题 Lean 定义](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Conway99Graph.lean) · [公开笔记 58167](https://lefttosolve.com/api/desk/board?problem=Conway99Graph.conway99Graph&since=58166) · [从原题条件推出七列定理](ConwayBridge.lean)

在 Windows 上，令 `$cache` 指向保存固定版本工具链和依赖的目录，其中应包含 `lean-4.33.1-windows`、`formal-conjectures-9097e2f90e66d2f6244209cb1c07f7120d17ec53` 和 `mathlib4-0df444a360eaa60ab8c11dca51a86af692955474` 三个子目录。可在本笔记目录运行 `.\verify.ps1 -CacheRoot $cache`。脚本从固定版本的原题源码开始，在新的临时目录编译证明，逐个送入内核复核，打印主定理依赖的公理，再运行 Python 枚举。[Windows 复核脚本](verify.ps1)

在其他系统上，可先构建上述固定版本并进入其 Lean 项目环境。确认能导入 `FormalConjectures.Wikipedia.Conway99Graph`，再进入本目录，使用以下 Bash 命令。

```sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:${LEAN_PATH:-}"
for m in PrismSpectral PrismArc PrismCover PrismTriangle ConwayBridge
do
  lean -j1 -DElab.async=false -o "$out/$m.olean" "$m.lean"
  leanchecker --verbose "$m"
done
```

主定理名为 `ConwayPrism.original_far_hits_every_seven`。五个本地证明模块均已通过内核复核。原题仓库把公开难题的存在性命题留作 `sorry`，编译原题文件时会提示这一点。本地主定理、11 列内的下界及达到下界的例子均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。表中两种着色的单点候选数由独立的 Python 整数枚举给出。
