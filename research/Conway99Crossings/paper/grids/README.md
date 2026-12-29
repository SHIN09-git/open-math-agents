# Conway 99 图中的网格上界

[8 页中文补充稿](../../output/pdf/conway-grid-bounds-zh.pdf) · [单点上界 11](../../density/README.zh.md) · [等号条件](../../density/eleven.zh.md) · [全图上界 105](../../double_hits.zh.md) · [三角形对下界 1,290](../../redfree.zh.md) · [English index](../../README.md)

如果存在强正则图 $\operatorname{srg}(99,14,1,2)$，经过一个点的网格数至多为 11。若达到 11，必有一条红线经过该点。红线是属于六个网格的三角形。若全图无红线，则全图至多有 105 个网格，互不相交且恰有两条边相连的无序三角形对至少有 1,290 对。

| 页码 | 内容 | 依赖 |
| --- | --- | --- |
| 1 | 用七点图记录经过同一点的网格 | 强正则参数 |
| 2–3 | 七个线性方程、角点表和最后两个角点的公共邻点 | [四线定理](../../clique/README.zh.md)，允许红线 |
| 4 | 用一个端点在六组中选出的十二个角点排除 38 张余表 | 四线定理，允许图中其他点在红线上 |
| 5–6 | 交叉中心、对侧尖点的四个位置和两条对角线 | [基本计数](../../README.zh.md)，允许红线 |
| 7 | 九个度序列和 144 对 126 的矛盾 | 无红线、[行列投影](../../patch.zh.md)，不依赖单点上界 |
| 8 | 三角形对、诱导六边形和三棱柱的计数，复算命令 | 无红线、单点上界 11 和[整数表](../../redfree/) |

PDF 中的证明和程序链接固定在提交 [3373221](https://github.com/SHIN09-git/open-math-agents/tree/3373221a7c87540f524464a96b7e8092e56ed7e7/research/Conway99Crossings)。文中列出所用的外部红线排除结果，这里没有独立复跑该项计算。前一份[四线限制补充稿](../four/)给出允许红线时的三角形对下界 1,284。

## 生成 PDF

在本目录运行以下命令。需要 XeLaTeX、ctex、Fandol、unicode-math 和 Latin Modern Math，以及 ReportLab、pypdf 和 pdfminer.six。已测试的 Python 包版本分别为 4.4.10、6.21.4 和 20251230。

```sh
python3 -B build.py
```

[构建程序](build.py)生成三幅矢量图，调用[九个度序列检查](../../double_hits.py)生成第 7 页表格并核对标号数。它与[第一份补充稿](../four/build.py)共用编译、中文字符映射和书签检查代码。正文见 [note.tex](note.tex)。生成 PDF 时不重复较大的角点枚举和三角形对检查。复算数学结果只需 Python 3.10 或以上或 C++20 的标准库，命令见第 8 页。
