# Conway 99 图至多有 96 个网格

[9 页中文 PDF](../../output/pdf/conway-grid96-zh.pdf) · [正文](note.tex) · [构建程序](build.py) · [完整证明](../../density/linebudget.zh.md) · [Proof in English](../../density/linebudget.md)

若强正则图 $\operatorname{srg}(99,14,1,2)$ 存在，其中的诱导 $3\times3$ 车图至多有 96 个。短文说明计分方法和有限枚举，给出一张矩阵的四种读法，不假定上界可以取到。

| 页码 | 内容 | 用于核对的资料 |
| --- | --- | --- |
| 1–2 | 为什么总分会差 12,285 分 | [逐点上界](../../density/nine.zh.md)、[红线](../../red_cube.zh.md)、[局部分数](../../density/linebudget/points.txt) |
| 3–4 | 交叉怎样按连接边计八次，反向计分时哪些项相消 | [正方形匹配](../../density/squares.zh.md)、[系数](../../density/linebudget/rates.txt) |
| 5 | 通过三个纤维的匹配核对每条线的补分 | [783 条补分](../../density/linebudget/fees.txt)、[逐线检查](../../density/linebudget/fibres.cpp) |
| 6 | 七种七边子图和十九种八边子图的排除 | [输入](../../density/linebudget/cases.txt)、[计数](../../density/linebudget/square-counts.txt) |
| 7–8 | 从 122,359 张矩阵筛出 142 组，再查 24,858 张完整角点表 | [高分数据](../../density/linebudget/high.txt)、[二阶矩和邻接方程](../../density/linebudget/moments.cpp) |
| 9 | 用十二条非边解读高分数据的前四行 | [复算入口](../../density/linebudget/run.sh) |

**复算数学结果。** 在 [`density/linebudget`](../../density/linebudget/) 运行 `bash run.sh`。需要 Python 3.10 以上和 C++20 编译器。`bash run.sh quick` 读取已存的 26 张图搜索记录，仍从头检查补分表、两套高分枚举、完整角点表和总分。先前各定理的复核见[完整证明第 6 节](../../density/linebudget.zh.md#6-复算)。

**重建短文。** 在本目录运行 `python3 -B build.py`。构建程序读取已存的复算记录，核对表格合计、非边次序、补分示例和分数，再生成五幅矢量图及附表。它不重跑完整枚举。编译和文字映射共用[四线补充稿的构建程序](../four/build.py)，需要 XeLaTeX、ctex、Fandol、unicode-math、Latin Modern Math 和 Python 包 ReportLab、pypdf、pdfminer.six。短文内的资料链接固定在提交 [8131af2](https://github.com/SHIN09-git/open-math-agents/tree/8131af2b900c33b68881506dcd3c57dccb708fcf/research/Conway99Crossings)。
