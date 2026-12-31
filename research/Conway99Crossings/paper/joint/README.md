# Conway 99 图中至少有 1,338 对三角形

[12 页中文 PDF](../../output/pdf/conway-joint1338-zh.pdf) · [正文](note.tex) · [构建程序](build.py) · [完整证明](../../joint.zh.md) · [Proof in English](../../joint.md)

这里计数的是互不相交、恰好由两条边相连的三角形无序对。结论以参数为 $(99,14,1,2)$ 的强正则图存在为前提。第 11 页给出一个只需查看两列数据的判据。第 10 页的例子同时违反两项检查。

| 页码 | 内容 | 复算资料 |
| --- | --- | --- |
| 1–2 | 尖点、三个纤维和七条线的点图 | [尖点计数](../../double_hits.zh.md)、[红线](../../red_cube.zh.md) |
| 3–5 | 连接边怎样限制选取次数，为什么总分差 51 | [三线计数](../../triads.zh.md)、[连接边和奇偶性](../../joint/charges.py) |
| 6 | 从逐点不等式筛到 185 张缺额表 | [范围检查](../../joint/ranges.cpp)、[逐点程序](../../joint/points.py)、[缺额表](../../joint/pending.txt) |
| 7–8 | 读第 22 张矩阵，恢复同一组在两条基线上的邻点记录 | [矩阵](../../joint/grams.py)、[逐线匹配](../../joint/lines.py)、[最后 74 项](../../joint/last.txt) |
| 9–10 | 115,028 张完整表中有 513 张通过单点检查，边的两端能否同时选中对方 | [角点枚举](../../joint/corners.cpp)、[逐边复算](../../joint/edges.py)、[例子](../../joint/example.txt) |
| 11 | 完美匹配要求第十组提供常数，两个坐标就能排除 513 张表 | [直接读表](../../joint/flat.py) |
| 12 | 求和、推论和程序索引 | [运行脚本](../../joint/run.sh) |

**复算数学结果。** 在 [Conway99Crossings](../../) 目录运行 `bash joint/run.sh`。需要 Python 3.10 以上和 C++20 编译器。只核对第 11 页的例子可运行 `python3 -B joint/flat.py`，不需要编译。前文结果的复核入口见[完整证明第 7 节](../../joint.zh.md#7-复算)。

**重建短文。** 在本目录运行 `python3 -B build.py`。程序从已存的整数表读取例子和统计数字，核对组号、组间边数、两条基线的记录、两个方向的选法数和第 11 页的十组数据，再生成六幅矢量图和两份表格。编译和文字映射共用[网格上界](../linebudget/build.py)与[四线补充稿](../four/build.py)的程序。需要 XeLaTeX、ctex、Fandol、unicode-math、Latin Modern Math 和 Python 包 ReportLab、pypdf、pdfminer.six。PDF 内的资料链接固定在提交 [898d3de](https://github.com/SHIN09-git/open-math-agents/tree/898d3de68dc57a11d09ec30f51f0722485f8044d/research/Conway99Crossings)。
