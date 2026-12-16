# A067599：五个不同素因子时，最大的必须只出现一次

如果一个数恰有五个不同的素因子，且把它们连同指数顺次拼起来正好得到自己，那么**最大的素因子的指数只能是 1**。这并不意味着存在这样的数，也没有要求另外四个指数都是 1。

前两次分别排除了[末指数至少 3](../five-prime/) 和 [末指数为 2、至少一个中间素数重复](../five-prime-repeat/)。最后一个分支形如 $2^a q r s t^2$。这里先用编码的位数和末尾同余把最大素数 $t$ 压到 239,791,576 以内，再通过一个整数参数同时恢复两个中间素数。所有可能的位宽都在搜索内，不是只验若干位数以内的例子。

[数学说明和整数范围](proof.md) · [结果汇总](report.json) · [独立计算的尾部计数](tails.txt)

## Reproduction

This is a finite computational argument using the two linked earlier
results. Use Python 3.10+ and a 64-bit GCC or Clang with C++17 and the
128-bit integer extensions, on Linux. Allow at least 1 GiB free memory
per concurrent worker. First audit the compressed records and controls:

~~~sh
sha256sum -c SHA256SUMS
python3 -B verify.py | diff -u report.json -
g++ -O3 -std=c++17 tails.cpp -o tails
./tails | diff -u tails.txt -
g++ -O2 -std=c++17 -DNO_SIMD -fsanitize=undefined -fno-sanitize-recover=all probe.cpp -o plain
python3 -B differential.py ./plain | diff -u differential.txt -
g++ -O2 -std=c++17 -march=native -fsanitize=undefined -fno-sanitize-recover=all probe.cpp -o probe
python3 -B differential.py ./probe | diff -u differential.txt -
~~~

For the actual search, run in a fresh directory for the job outputs:

~~~sh
g++ -O3 -std=c++17 -march=native cube.cpp -o cube
python3 -B run_cube.py --dir fresh
python3 -B verify.py --dir fresh | diff -u report.json -
~~~

Allow hours. For purely scalar processing add `-DNO_SIMD`.
Otherwise the vectorized word sieve is used where AVX-512DQ is
available. To parallelize append `--start i --step n` to the driver,
one worker for each i=0,...,n−1; do not assign a range concurrently
to two workers. Completed files are reused; a new independent run
requires a new folder. An unexpected hit stops the driver with the
unabridged temporary output retained.

The archived ledger, cells-00.txt through cells-04.txt, is concatenated
in numeric order without separators (ASCII with LF, 192 rows per
piece except the last). Its columns are job ID followed by the fields
listed in [run_cube.py](run_cube.py). Each row covers one terminal
range, width, exponent and first-middle-prime width. A *pair* counts
a pair of tail and first-middle prime for fixed widths, not a solution.
*ordered* is after reconstruction but before the final product and
primality checks; *sum* is a diagnostic checksum modulo $2^{64}$.
The two empty ranges have no ledger rows; their coverage is required
by the separate tail counts and the fresh-job verification.
