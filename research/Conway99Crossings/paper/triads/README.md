# 三条线留下的未选线对

[14 页中文 PDF](../../output/pdf/conway-triads-zh.pdf) · [正文](note.tex) · [图表和构建程序](build.py) · [中文证明](../../triads.zh.md) · [Proof in English](../../triads.md)

如果强正则图 $\operatorname{srg}(99,14,1,2)$ 存在，它至少含 1,326 对互不相交、恰有两条边相连的三角形。这里按无序对计数。图的存在性仍未解决。

| 页码 | 内容 | 相关证明 |
| --- | --- | --- |
| 1–3 | 两个尖点、交叉、指定线的损失 | [选取上限](../../capacity.zh.md)、[重复尖点](../../repeats.zh.md) |
| 4–5 | 沿连接边计分，为三条小线留下一个单位 | [偶圈](../../bridges.zh.md)、[小线](../../excess.zh.md) |
| 6–7 | 同一网格和同一条线上的修正，消去网格总数 | [三个纤维](../../fibers.zh.md)、[全图求和](../../triads.zh.md) |
| 8–11 | 分组恒等式与五张表的手算证明 | [角点向量](../../cuts.zh.md)、[逐表检查](../../triads.py) |
| 12 | 三组有向乘积 | [允许的角点行](../../oriented.zh.md) |
| 13–14 | 逐点检查、余量为零的例子、复算命令 | [838 行整数表](../../triads/bound_shapes.txt)、[C++20](../../incidence/triads.hpp) |

有红线时直接应用[二十条线的计数](../../red_cube.zh.md)。无红线时使用[四线定理](../../clique/README.zh.md)。文内的项目链接固定在提交 [97fb5a3](https://github.com/SHIN09-git/open-math-agents/tree/97fb5a3c64cbfab61e113cbbe787de051957d18b/research/Conway99Crossings)。

复算数值时，在研究目录运行 `python3 -B triads.py`，或在 `incidence` 下编译 `capacity.cpp` 并运行 `./capacity --triads`。另可运行 `python3 -B triads/local.py` 检查线对、偶圈和网格。生成 PDF 与证明的整数检查可以分开进行。

在本目录运行 `python3 -B build.py` 可重新生成 PDF。构建程序读取缺额表和乘积系数，核对行数、重标号数、三组最小值以及求和常数，生成五幅矢量图。第一幅复用[两条连边示意图](../odd/build.py)，与[四线补充稿](../four/build.py)共用编译和文字映射程序。需要 XeLaTeX、ctex、Fandol、unicode-math、Latin Modern Math 和 Python 包 ReportLab、pypdf、pdfminer.six。
