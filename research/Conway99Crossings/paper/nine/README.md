# Conway 99 图至多有 99 个网格

[10 页中文 PDF](../../output/pdf/conway-grid99-zh.pdf) · [正文](note.tex) · [图表和构建程序](build.py) · [完整证明](../../density/nine.zh.md) · [Proof in English](../../density/nine.md)

如果强正则图 $\operatorname{srg}(99,14,1,2)$ 存在，它至多含 99 个诱导的 $3\times3$ 车图。若达到这个上界，则每个点恰在九个网格上，且没有一条线同时属于六个网格。这里没有假设原图有对称性。

| 页码 | 内容 | 可单独核对的资料 |
| --- | --- | --- |
| 1–2 | 从全图转到一个点，再到 84 行整数表 | [单点上界](../../density/README.zh.md)、[十一个网格](../../density/eleven.zh.md)、[红线计数](../../red_cube.zh.md) |
| 3 | 特征向量方程与公共邻点方程 | [Python 检查](../../density/nine/replay.py) |
| 4–5 | 两个邻接块如何排除每张候选表 | [四张表的短复核](../../density/nine/four.py)、[独立的 C++ 检查](../../density/nine/finish.cpp) |
| 6 | 75 个补图的枚举范围和复核范围 | [四线定理](../../clique/README.zh.md)、[逐图计数与摘要](../../density/nine/all75.txt) |
| 7–8 | 还原输入所需的全部数字和复算命令 | [原始输入](../../density/nine/four58.txt)、[完整复核](../../density/nine/audit.py) |
| 9–10 | 两条线的端点、三种二二划分和联合行和 | [端点证明](../../density/nine/endpoints.zh.md)、[独立复核](../../density/nine/endpoints.py) |

只复查最后四张表时，在 [`density/nine`](../../density/nine/) 运行 `python3 -B four.py`。仅需 Python 3.10 或更新版本的标准库及仓库内的源文件。程序核对换标号，四张表合计试探 46 次，按对称性只计两张代表时为 23 次。

第二种证明只需[独立脚本](../../density/nine/endpoints.py)和[四张原表](../../density/nine/four58.txt)。运行 `python3 -B endpoints.py` 即可重算第 10 页的表。加 `--all-rows` 可取消相同行的合并。复核完整枚举另见[第 5 节](../../density/nine.zh.md#5-结果和复算)。PDF 中的项目链接固定在提交 [e2d7426](https://github.com/SHIN09-git/open-math-agents/tree/e2d742644bbfb4a885b0f10602d4dd714523a15c/research/Conway99Crossings)。

在本目录运行 `python3 -B build.py` 可重新生成 PDF。构建程序读取四张原表与逐图计数，核对换标号和汇总数字，生成四幅矢量图和附表。构建时重跑端点证明的单线和双线检查。第 4 至 5 页的矩阵图采用短复核中列出的预期值。完整枚举须另行运行。编译和文字映射与[四线补充稿](../four/build.py)共用，需要 XeLaTeX、ctex、Fandol、unicode-math、Latin Modern Math 和 Python 包 ReportLab、pypdf、pdfminer.six。
