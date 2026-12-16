# A067599：全范围排查到 24 位

把一个整数的不同素因子从小到大排好，依次写下“素数、指数”，连指数 1 也要写，拼出的数字能否等于原数？

结合[上一轮](../all-23/)，这里的穷举结论是：**从 2 到 $10^{24}-1$ 都不行**。如果存在这样的数，至少有 25 位。不限制不同素因子的个数，但没有解决任意长度上的存在性。

新一位会让最宽的倒数第二个素数超出旧筛表。恰好在这条边界，最后两个指数都必须是 1；整个方程可以写成两个整数相乘等于一个已知数。26 种前缀合计只需核对 936 个正因数。其余部分分作 89 个任务检索。三素数这个子情形在仓库里已经有 24 位结果，本次扩展的是不限素因子个数的范围。

[数学说明](proof.md) · [边界证书](certificate.json) · [边界核对](large.json) · [主体汇总](report.json)

## Reproduction

Linux x86-64, GCC or Clang with unsigned 128-bit integers, Python 3.10+
(standard library). In this directory:

~~~sh
sha256sum -c SHA256SUMS
python3 -B verify_large.py | diff -u large.json -
python3 -B verify24.py | diff -u report.json -
g++ -std=c++17 -O2 -DPLAIN_INTEGER -fsanitize=undefined -fno-sanitize-recover=all synthetic.cpp -o synthetic
./synthetic | tail -1 | diff -u synthetic.txt -
~~~

With AVX-512F and AVX-512DQ, additionally check the optional fast filter:

~~~sh
g++ -std=c++17 -O2 -march=native -ffp-contract=off -fno-fast-math -fsanitize=undefined -fno-sanitize-recover=all test_mask.cpp -o test_mask
./test_mask | diff -u test_mask.txt -
~~~

The first verifier actually exhausts the exceptional widths; the
second checks saved job records only. **For a new full search** run
the exceptional-width verifier and the following, using a new job folder:

~~~sh
g++ -std=c++17 -O3 -march=native small.cpp -o small
g++ -std=c++17 -O3 -march=native -ffp-contract=off -fno-fast-math wide.cpp -o wide
python3 -B run24.py --dir fresh
python3 -B verify24.py --dir fresh | diff -u report.json -
~~~

For a slower exact-integer-only replay add `-DPLAIN_INTEGER` when
building wide.cpp. Do not use fast-math. The vector filter uses
round-to-nearest binary64 and recomputes survivors with integers;
its one-sided error estimate is in §4. Allow hours and at least
512 MiB per worker. The optional flags `--start j --step m` split
the 89 jobs among workers j=0,...,m−1. Do not assign a job concurrently
to multiple workers. Existing finished files are reused. With
`--mode single`, `square`, `higher` or `small`, start and step
apply only to that class. A candidate or malformed job is an error,
not a negative result.

The logical single.txt, square.txt, higher.txt and small.txt ledgers
are stored as 4, 1, 4 and 1 consecutive parts respectively, beginning
at suffix -00.txt. Join in numeric order, as bytes without separators.
The verifier checks the reassembled SHA-256 values in report.json;
its collection option writes the chunked version.
