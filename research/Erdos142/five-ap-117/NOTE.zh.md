# 在 1 到 117 中选数并避开五项等差数列

记 r₅(n) 为从 1 到 n 中能选出的、不含五项等差数列的最大点数。这里的公差取正整数。本轮固定 1、2、116、117，要求与 MacChan1203 原 68 元清单的交集至多为 64。找到了符合这些限制的 68 元集合。全局搜索未找到 69 元解，也未证明上界 68。结合已有的 r₅(115) = 67，范围仍为 **68 到 69**。[原清单与 Lean 文件](https://github.com/MacChan1203/open-math-agents/blob/90e81c96fdb8fabf0a42d25edca3383c9ceac410/research/erdos142/Erdos142Finite.lean) · [OEIS A003004 数表](https://oeis.org/A003004/b003004.txt)

## 一个符合四个必选数的 68 元集合

```text
1 2 3 4 6 7 8 9 11 12 13 14 16 17 18 19
27 28 29 31 32 33 34 36 37 38 39 41 42 43 44 51 52 54
63 64 65 66 68 69 70 71 77 78 79 81 82 83 84 86
92 94 95 97 98 101 103 105 106 107 108 110 111 112 113 115 116 117
```

它与原清单恰好重合 **53** 个。按除以 5 的余数 0、1、2、3、4 排列，五类的点数依次为 **6、16、16、16、14**。Lean 核验了点数、必选数、交集和无五项等差数列，并把它接到了题库使用的极值定义。Python 另行逐条检查了区间内的 1,653 条五项等差数列。[Lean 证明](FiveAP117.lean) · [点表与检查数据](results.json)

直接加进 26 会产生恰好两条五项等差数列，分别为 `13 26 39 52 65` 和 `26 39 52 65 78`。另一次搜索找到一份恰有一条冲突的 69 元清单，唯一的数列是 `25 46 67 88 109`。那份清单在一个模 5 余数类中只有 3 个点。两份候选都收录在数据文件中，可用同一个程序复核。[检查程序](check_117.py)

## 排除了哪些 69 元候选

| 条件或结论 | 依据与范围 |
|---|---|
| 69 元解必须包含 1、2、116、117，任意无五项等差数列集合至多有 69 个点 | 两端各取一个长度为 115 的区间，分别是 `[1,115]` 和 `[3,117]`。每个区间至多容纳 67 个点，要凑够 69，就须取区间外的两个点。Lean 以公开的 r₅(115) ≤ 67 为前提证明这两项结论。[证明](FiveAP117Bounds.lean) |
| 只用四个必选数，69 元解与原清单最多重合 57 个 | 若删去原清单中的 d 个，便要从清单外加入 d + 1 个。Lean 完整排除了删去 0 到 10 个旧点的情形。位向量判定使用 Lean 的原生 LRAT 证书检查器。[证明](FiveAP117Overlap.lean) |
| 五个模 5 余数类各至少有 6 个点 | HBreitkreutz 已公开证明这个计算结论，原结果不需要四个必选数。本次在四个必选数下重新枚举了各余数类恰有 3、4、5 个点的情形。0、1、2 个的情形由其余四类至多容纳 66 个点直接排除。[前人计算及源码](https://github.com/HBreitkreutz/open-math-agents/tree/21a724b79453d7f70447e70b5d46f73fdf75b5f3/research/erdos142/five-fibres) |
| 余数 1 和 2 两类各至少有 7 个点 | 它们分别含必选数 1、116 和 2、117。第一类恰有 6 个点时，其他四类只有 10 种点数组合可以凑到 69。C++ 穷举这 10 种组合，都无法补入 6 个点。把每个点 x 换成 118 − x，可得第二类的结论。长度为 23、24 的单个余数类至多能分别选 16、17 个点，这两个上限和投影性质已另经 Lean 证明。[枚举记录](results.json) · [局部上限的 Lean 证明](FiveAP117Fibres.lean) |
| 再用 5 的倍数至少有 6 个，Lean 证明 69 元解与原清单最多重合 55 个 | 原清单只有 3 个 5 的倍数，因此至少要补入 3 个原先没有的倍数。Lean 又排除了删 11、12 个旧点的情形。先添后删的程序得出相同结果。另一份先删后添的程序对删 12 个的情形复核了 157,836,422 个删点记录，解数为零。[Lean 证明](FiveAP117Sparse.lean) |
| 在相同条件下，删 13 个旧点也不够，重合上限降到 54 | 20 个可新增的 5 的倍数共有 1,140 个三元组。按照新增的三个最小倍数分为六组，每组完整枚举 190 个三元组，均无解。用同样的分组重跑删 12 个的情形，全部节点计数与未分组的枚举吻合。单独为删 13 个生成 Lean 证书的尝试超时，这一步的依据是完整的 C++ 枚举。[六组原始记录和源码补丁](search-replay.zip) |

sturdy4days 先前已将类似方法用于另一份 68 元清单，并对那份清单得出重合上限 55。他们的清单和这里的 MacChan1203 清单只有 41 个共同元素，余数类中最少的点也位于不同的类。本次采用他们的两种枚举思路，将起始清单、四个必选数和相应的余数类换成本题指定的数据，重新运行。[sturdy4days 的方法与原结果](https://github.com/sturdy4days/open-math-agents/blob/a64df5ad14a923865458a110994b0c56d60e6402/research/Erdos142/exchanges/Exchanges.md)

三次全局 CP-SAT 搜索分别运行 900、300、210 秒，另一次布尔求解运行 390 秒，四次都未判定有没有 69 元解。最后一次搜索同时限制了候选与原清单及其反射的重合数，两者都至多为 54。固定三个余数类、改变另外两个类的搜索另记录了 547 个不同的 68 元集合。端点所在余数类恰选 7 个点时，20 种点数组合中只完整查了 6 种，因此这项搜索没有把下限再推到 8。[运行结果](results.json)

## 复核

在本目录运行 `python check_117.py`，只需要 Python 标准库。程序检查旧清单、上面的 68 元集合、两份有冲突的 69 元集合、已完成的 39 种模 5 点数组合，以及删 12、13 个旧点的六组汇总是否齐全。

重跑这 39 种组合需要 Git、C++20 编译器及 Python。在 Linux 下运行下面的命令即可。程序取回固定版本的源码，核对摘要、应用补丁、编译，并将各组合的计数与记录逐项比较。本次从补丁重新编译后，39 种组合的计数全部重现。也可用 `--source 路径` 指定本地的同版本原始源码。程序内部以 `(x-1) % 5` 编号，因此日志中的类 0、1 对应本笔记的余数 1、2。[已有枚举程序](https://github.com/HBreitkreutz/open-math-agents/tree/ed59d55e87b7a6eea0c33fdb8dbf4c1163b9fae2/research/erdos142/five-fibres) · [本轮改动](five_fibres.patch)

```sh
python3 check_117.py --replay-fibres --jobs 3
```

Lean 版本为 4.33.1。题库使用固定提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，mathlib 使用 `0df444a360eaa60ab8c11dca51a86af692955474`。在题库目录先构建 `FormalConjecturesForMathlib.Combinatorics.AP.Basic`，再通过 Lake 启动继承依赖路径的终端。下面的 `/path/to/Erdos142` 指本笔记目录。[题库固定版本](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
lake build FormalConjecturesForMathlib.Combinatorics.AP.Basic
lake env bash
notes=/path/to/Erdos142
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for m in FiveAP117 FiveAP117Overlap FiveAP117Bounds FiveAP117Fibres FiveAP117Sparse; do
  lean -j1 -DElab.async=false --root="$notes" -o "$out/$m.olean" "$notes/$m.lean" || exit 1
  leanchecker --verbose "$m" || exit 1
done
```

复现包中的 `REPLAY.md` 说明了全局搜索、局部修补和两种交换枚举的运行方式。限时搜索会随处理器和线程调度改变探索顺序，完整枚举可比对固定的整数计数。[搜索复现包](search-replay.zip)
