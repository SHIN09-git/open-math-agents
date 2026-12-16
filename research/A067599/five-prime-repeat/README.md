# A067599：最大素因子若出现两次，中间三个就只能各出现一次

在 [五种不同素因子，最大素因子最多出现两次](../five-prime/) 的基础上，
这里处理它恰好出现两次的情形。此时，若拼接数等于原数，它必须形如

$$
2^a q r s t^2,\qquad 2\le a\le39,\quad 2<q<r<s<t\ \text{均为素数}。
$$

原因是末位为 2 先把第一个素因子锁定为 2；中间再有任何一个素因子重复，
最大的素因子 $t$ 就不能超过 25,276,251。两套程序分别从商和数字段入手，
扫过 159,873,769 组外层参数与数字宽度，最后得到相同的 491 组素数及指数。
一组也没通过倒数第二个素数幂的整除检查。例如 $2^3,13,191,271^3,479^2$
对应的编码是 23131191127134792。它能被 $2^3,13,191,479^2$ 各自整除，
但除以 $271^3$ 还余 16,957,410。

这项结论不限制原数的总位数。**这里只排除中间还有重复的情况**，
不排除上述剩余形式，也没有处理最大素因子只出现一次的分支。
[推导](proof.md) · [精确复核结果](report.json)。有限计算证明，非 Lean 核验。

## 复算

需要支持 128 位整数的 GCC 或 Clang，以及 Python 3.10+ 的标准库。
在本目录运行 Bash：

~~~sh
set -euo pipefail
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
for name in square reverse; do
    g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all "$name.cpp" -o "$tmp/$name"
    "$tmp/$name" | diff -u "$name.txt" -
done
python3 -B verify.py | diff -u report.json -
~~~

两份文本各自包含全部 491 条候选记录，顺序不同。Python 逐条核对，
并用试除法和任意精度整数重算候选；只跑 Python 不能核验穷举覆盖范围。
