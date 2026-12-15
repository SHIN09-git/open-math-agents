# 117 和 118 个位置上的五项等差数列

在 1 到 117 里，最多能选 **68 个**数而不凑成一条五项等差数列；把终点放宽到 118，最多 **69 个**。这是有限范围计算结果，不是 Erdős 第 142 题的渐近解答。

[此前有人报告过 117 的计算上界](https://github.com/lefttosolve2/open-math-agents/issues/39807#issuecomment-7265871090)。这里重新设计了两套完整搜索，**不引用以前区间的上界表，也不预设必须选哪些端点**。两套都利用了 69 个数至少有 35 个同奇偶性的事实；一套从 18 位前缀出发，另一套再按模 4 分解，直接从原区间生成限制，连左右翻转都选相反一边。汇总回 2,048 个分组，每组的集合大小分布、实际测试数和代表指纹一致。

[推导与程序说明](proof.md) · [统计结果](report.json) · [旧版 68 点构造及 Lean 工作](../FiveAP117.lean)

另有一个[126 格可取 71 点的构造](verify126.py)：把已知的第二个 118 格构造向右平移八格，去掉第 80 格，加上第 1、2、5 格。这只是下界。

**证据边界：** 读汇总文件不能证明搜索没有漏分支。两个程序由同一研究过程开发，不是两方独立同行评审。目前没有全局上界的 Lean 或 LRAT 证书。

## Reproduction

Linux x86-64; Python 3.10+ standard library; recent GCC or Clang supporting
the 64-bit integer builtins; normal Linux stack size (8 MiB suffices).
No network, database or solver required. Run from this directory.
First, check the saved ledger, both 118-point masks and the tests:

~~~sh
sha256sum -c SHA256SUMS
python3 -B verify.py | diff -u report.json -
python3 -B verify126.py | diff -u lower126.txt -
g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all differential.cpp -o differential
g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all reference_test.cpp -o ref_test
./differential | diff -u test.txt -
./ref_test | diff -u ref_test.txt -
~~~

The differential test above uses the portable extraction/deposition path
when the compiler target does not enable BMI2. Repeat its build with
`-march=native` on a BMI2 machine to check that path too.

For **complete recomputation**, use fresh output folders. Allow hours
on a single core, depending on hardware. Either executable exits with
a nonzero code and prints the masks to standard error if it encounters
a prospective solution. No negative-search row is recorded for a failed
execution.

~~~sh
g++ -O3 -std=c++17 -march=native search.cpp -o search
g++ -O3 -std=c++17 -march=native reference.cpp -o reference
python3 -B run.py --dir fresh-shards
python3 -B run_reference.py --dir fresh-parts
python3 -B verify.py --shards fresh-shards --parts fresh-parts | diff -u report.json -
~~~

To check either search separately, give just its directory to the last
command. To resume an interrupted search, rerun its driver with the
same directory; existing complete outputs are reused, so this is not
a from-scratch check. For parallel work, both drivers accept
`--start j --step m` for workers `0 <= j < m` (at most 128 workers
if both use this partition). Use nonoverlapping ranges, wait for all
workers before verification, and do not trust files from other
runs as fresh work. To produce the compact reports in a separate,
previously absent directory instead of comparing them, pass
`--collect new-output` together with both directories.

## Ledger storage

Only the storage layout changes. The logical `ledger.txt` is eight
contiguous ASCII pieces, [00](ledger-00.txt), [01](ledger-01.txt),
[02](ledger-02.txt), [03](ledger-03.txt), [04](ledger-04.txt),
[05](ledger-05.txt), [06](ledger-06.txt), [07](ledger-07.txt), in numeric
order. Each holds 256 LF-terminated rows, i.e. 128 consecutive group
numbers in parity order 0 then 1. Concatenate bytes without adding a
separator or translating newlines. `verify.py` does this automatically
and checks the SHA-256 of the entire 169,760-byte stream:

~~~sh
cat ledger-0[0-7].txt | sha256sum
# f231aaa6ba36e013b568797a5f2e9fb7c2e27267daae6ac76262b844074de9bf  -
~~~

The two search programs, their partitions and the aggregate report are
unchanged. `--collect` still writes a single `ledger.txt` in the new
output directory; this can be compared to the concatenation above.
