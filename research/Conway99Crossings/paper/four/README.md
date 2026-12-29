# Conway 99 图中的四线限制

[8 页中文补充稿](../../output/pdf/conway-four-lines-zh.pdf) · [四线定理](../../clique/README.zh.md) · [下界 1,284](../../four.zh.md) · [English proof](../../four.md)

假设存在强正则图 $\operatorname{srg}(99,14,1,2)$。过同一点的四个三角形不可能两两共网格。这个限制把原来点检查的 587 个代表减至 487 个。结合新的整数表，互不相交且恰有两条边相连的无序三角形对数至少为 1,284。图的存在性仍未解决。

| 页码 | 内容 |
| --- | --- |
| 1–2 | 两条线的四个角点，三类角点的邻点数，以及能完成匹配的两种十九点图 |
| 3–4 | 六次划分、互补正方形的匹配、192 张候选图的四个同构类及负二次型 |
| 5 | 由[原始短表](../../clique/witnesses.txt)生成的四张图与四个整数向量，可逐边复算 |
| 6 | 调用[点与网格求和](../../balance.zh.md)、[汇总式](../../interval.zh.md)及[缺额枚举](../../deficits.zh.md)，消去网格数 |
| 7 | 用公共邻点数直接推导六边形与三棱柱的计数恒等式 |
| 8 | 复算命令、检查结果和参考资料 |

PDF 中的程序和证明链接固定在提交 [c546db4](https://github.com/SHIN09-git/open-math-agents/tree/c546db4c73ca2e906a42686f1a797f3d683e9fe7/research/Conway99Crossings)。复算数学结果只需 C++20 和 Python 3.10 或更高版本的标准库。先做[结构检查](../../clique/README.zh.md)，再做[整数检查](../../four.zh.md)。[此前的英文稿](../README.md)保留了下界 1,272 的证明。

## 生成 PDF

从本目录运行以下命令。需要 XeLaTeX、ctex、Fandol、unicode-math 和 Latin Modern Math，另需 Python 包 ReportLab、pypdf 及 pdfminer.six。验证过的版本为 ReportLab 4.4.10、pypdf 6.21.4、pdfminer.six 20251230。

```sh
python3 -B build.py
```

[构建程序](build.py)在临时目录画矢量图，读取并核验四个代表及其向量，生成第 4、5 页的表，编译[正文](note.tex)，再为缺少显式字符映射的 Adobe-GB1 字体写入中文映射。程序会检查页数、书签和每页的中文页眉。生成 PDF 的步骤不重跑全套枚举。
