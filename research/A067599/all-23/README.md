# A067599：把全范围检索从 18 位延到 23 位

把一个数的素因子从小到大排好，逐个写下“素数、指数”，连指数 1 也要写；拼出来的十进制数字可能等于原数吗？这次的完整有限检索在 **2 到 $10^{23}-1$** 都没有找到。若存在不动点，至少需要 **24 位**。这不是不存在性证明，也不是所有特殊族中最远的结果：[旧版工作](../README.md) 已把**恰有三个不同素因子**的情形排查到 24 位。

关键改动是留出最后两个素因子一起求。假设倒数第二个素数有 $h$ 位，最大的有 $d$ 位，先比较固定点方程在上下边界的值，得到倒数第二个素数的必要区间，再精确解最后一个整数。这样不用把区间外的大量素数逐个代进去。

最后一个整数暂时不要求是素数时，全部检索只留下一个等式：

$$
2^5\cdot9^2=2592.
$$

**9 不是素数**，所以 2592 不是不动点。它的正规分解是 $2^5\cdot3^4$，编码为 2534。

[数学说明](proof.md) · [分片 00](coverage-00.txt) · [01](coverage-01.txt) · [02](coverage-02.txt) · [汇总](report.json)

## 复现

Linux x86-64、支持无符号 128 位整数的 GCC 或 Clang、Python 3.10+（只需标准库）。从本目录运行，先核对已有输出和人工构造的阳性对照：

~~~sh
sha256sum -c SHA256SUMS
python3 -B verify.py | diff -u report.json -
g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all synthetic.cpp -o synthetic
./synthetic | tail -1 | diff -u synthetic.txt -
~~~

这一步**不是**重新搜索。若要实际穷举全部 45 个任务，请使用一个全新目录：

~~~sh
g++ -std=c++17 -O3 -march=native small.cpp -o small
g++ -std=c++17 -O3 -march=native wide.cpp -o wide
python3 -B run.py --dir fresh
python3 -B verify.py --dir fresh | diff -u report.json -
~~~

单核请预留数小时；内存峰值主要是小因子个数分支的十亿以下素数筛，建议至少留 512 MiB。允许并行：把第三行分成若干个命令，在末尾添加 `--start j --step m`，其中 $j=0,\ldots,m-1$，让它们分担不同任务。也可单独加 `--mode small`（1 至 3 个不同素因子）或 `--mode single`、`--mode square`、`--mode higher`（至少 4 个，末指数分别为 1、2、3 至 80）。选择了模式后，分片序号在该模式内重新从 0 开始。没有必要让多个任务争抢同一分片。

用原目录重跑时会复用已完成的输出，不是从头复核。若程序遇到意外的候选，会留下对应的临时输出并报错，不应把未完成分片计作零。这里是整数计算与程序覆盖论证，尚未用形式化证明器审查，也不等于独立外部复核。

## 分片存储

只改变日志的存放方式，不改变搜索和汇总。原 `coverage.txt` 共 939 行，
按完整任务边界分三段存放：[00](coverage-00.txt) 为前三类的 41 个任务，
[01](coverage-01.txt) 为 higher-00 和 higher-01，[02](coverage-02.txt)
为 higher-02 和 higher-03。按编号直接拼接 ASCII 字节，不增加分隔符、
不转换 LF 换行。验证器会自动重组并核验 39,825 字节的原件：

~~~sh
cat coverage-0[0-2].txt | sha256sum
# 2b33d7c0de6a94b19dfaa19babe8f2e9c1f3f99df552bb7bd4764e8f604c1966  -
~~~

`--dir` 仍可直接比对 45 个任务原始输出；`--collect` 仍生成单件
`coverage.txt` 和原格式汇总。
