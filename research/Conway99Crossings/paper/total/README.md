# Conway 99 图至多有 105 个网格

[10 页中文补充稿](../../output/pdf/conway-grid105-zh.pdf) · [中文证明](../../grid105.zh.md) · [English proof](../../grid105.md) · [整数表](../../grid105.txt) · [Python](../../grid105.py) · [C++20](../../grid105.cpp)

若强正则图 $\operatorname{srg}(99,14,1,2)$ 存在，记其中诱导的 $3\times3$ 车图数为 $g$，属于六个车图的三角形数为 $R$。有

$$
(360+6R)(106-g)\ge45,\qquad g\le105.
$$

这一证明允许任意数目的红线，不依赖四线定理、单点网格上界或外部的红线排除计算。第 1 至 7 页给出结构引理和计数推导，第 8 至 10 页给出整数检查、求和及例子。公式编号与在线证明一致。另有[无红线时的 104 证明](../../grid104.zh.md)。

| 页码 | 内容 | 对照材料 |
| --- | --- | --- |
| 1–2 | 点图、网格恢复、排除度五和两个度四顶点的限制 | [基本计数](../../README.zh.md)、[角点引理](../../double_hits.zh.md) |
| 3 | 交叉、逐尖点的命中上限和度二线的未用次数 | [重复尖点](../../double_hits.zh.md) |
| 4 | 两条平行红线给出的三染色及唯一性 | [三染色引理](../../colour.zh.md) |
| 5–6 | 十五个三棱柱的面向量，十个面的度数和至多为 32 | [三条平行红线](../../parallel.zh.md) |
| 7–8 | 按度数求和、红线恒等式和七点图不等式 | [式 (1) 至 (7)](../../grid105.zh.md) |
| 9–10 | 逐列检查和转置、十五行权重、复算命令 | [整数表](../../grid105.txt)、[两套程序的比对](../../grid105.zh.md) |

PDF 内的证明和程序链接固定在提交 [c1bf077](https://github.com/SHIN09-git/open-math-agents/tree/c1bf077844164990489558c5a78286f960f711ce/research/Conway99Crossings)。此前的[网格上界补充稿](../grids/)另证每点至多属于 11 个网格，并给出没有红线时上界 105 的短证明。

## 复算与排版

复算不需要排版环境。在研究目录中运行 `python3 -B grid105.py`，或者在同一目录中编译并运行 [C++20 程序](../../grid105.cpp)。两个程序只用标准库。逐行比较余量的命令见[证明第 5 节](../../grid105.zh.md)。

重新生成 PDF 时，在本目录运行

```sh
python3 -B build.py
```

[构建程序](build.py)先调用 Python 检查点图和网格，再把核对过的 165 个整数写入第 10 页。它与[四线补充稿](../four/build.py)共用 XeLaTeX 编译、中文文字映射和书签检查，与[网格上界补充稿](../grids/build.py)共用第 1、3 页的两幅矢量图。第 5、9 页分别画出两种面匹配和交换行列的例子。[正文](note.tex)中不另存一份权重表。

需要 XeLaTeX、ctex、Fandol、unicode-math、Latin Modern Math 和 Python 包 ReportLab、pypdf、pdfminer.six。可在本地离线构建。
