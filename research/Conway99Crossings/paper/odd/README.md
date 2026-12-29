# 四对配偶和 1,305 对三角形

[20 页中文 PDF](../../output/pdf/conway-odd-zh.pdf) · [正文](note.tex) · [图表和构建程序](build.py) · [中文证明](../../mates.zh.md) · [Proof in English](../../mates.md)

设存在强正则图 $\operatorname{srg}(99,14,1,2)$。互不相交、恰好由两条边相连的三角形无序对至少有 1,305 对。因此图中至少有 210,591 个诱导六边形，至多有 951 个诱导三棱柱。图的存在性仍未决定。

| 页码 | 内容 | 对照材料 |
| --- | --- | --- |
| 1–3 | 两条连边、尖点、纤维、网格和局部超额 | [基本计数](../../README.zh.md) |
| 4–6 | 六个三棱柱、二十条线、六位坐标及两个正方形 | [红线证明](../../red_cube.zh.md) |
| 7–8 | 交叉计数，有红线时 $g\le86$、$n\ge1350$ | [逐行求和](../../red_rows.zh.md)、[重复尖点](../../double_hits.zh.md) |
| 9–10 | 奇数超额及九点子图的向量和 | [线的超额](../../excess.zh.md)、[向量恒等式](../../patch.zh.md) |
| 11–12 | 三组方向和交替变号 | [有向缺额](../../oriented.zh.md)、[四位串的证明](../../alternation.zh.md) |
| 13–14 | 匹配和两个相差二的连边数 | [奇数超额的证明](../../odd.zh.md) |
| 15–16 | 四对配偶的拆开次数、五个标号上的向量相消 | [1,305 的证明](../../mates.zh.md) |
| 17–18 | 怎样使用 107 行局部表并消掉网格项 | [局部表](../../mates/bound_shapes.txt)、[点不等式](../../balance.zh.md)、[求和公式](../../interval.zh.md) |
| 19–20 | 一个点的数值例子、诱导六点子图和复算命令 | [六点子图计数](../../four.zh.md)、[两套整数检查](../../mates.zh.md) |

第 2 至 8 页可以手算。无红线的证明引用[四线定理](../../clique/README.zh.md)、[每点至多十一个网格](../../density/README.zh.md)和已有的加权计数，所需证明和检查各有链接。PDF 的项目链接固定在提交 [e0d8609](https://github.com/SHIN09-git/open-math-agents/tree/e0d8609ee53249f987da395d26c3750356a8960a/research/Conway99Crossings)。

## 复算和排版

复算本篇的整数不等式时，在研究目录运行 `python3 -B mates.py`，或在 `incidence` 下编译 `audit.cpp` 并运行 `./audit --mates`。前提的检查另见上面两个结构定理。它们与生成 PDF 可以分开进行。

要在本目录重新生成 PDF，运行

```sh
python3 -B build.py
```

构建程序生成八幅矢量图。第 11 页的三行结果和 21 个最小值由 [oriented.py](../../oriented.py) 计算。它还读取[整数表](../../mates/)，检查消去网格项的条件和第 19 页的点余量。与[四线补充稿](../four/build.py)共用 XeLaTeX 编译、中文文字映射及书签检查。需要 XeLaTeX、ctex、Fandol、unicode-math、Latin Modern Math 和 Python 包 ReportLab、pypdf、pdfminer.six。
