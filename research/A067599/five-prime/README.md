# A067599：五种不同素因子时，最大素因子的指数不会超过 2

把每个素因子和它的指数按素因子从小到大拼接，指数为 1 也要写。
若结果恰好是原数 $p^a q^b r^c s^d t^e$，其中 $p<q<r<s<t$ 为素数，
则 $e\le2$。原数本身**不限位数**。这延续了[四种素因子](../four-prime/)
的研究，**没有**证明五种时 $e=1$，也没有排除固定点存在。

核心是反推：若 $e\ge3$，即使把其余各段都放到最宽，$t$ 也不超过 22,239。
之后不逐个猜中间三个素数，而把它们看成同一个数里的三段数字。
一边从整除条件枚举这三个数字段，另一边反过来枚举商、再剥掉十进制字段。
两次扫过的范围不同，最后却只剩相同的三组素数和指数，连第二个素数的
相应幂都除不尽拼接数。

[完整推导](proof.md) · [三组候选的精确乘积与余数](report.json)。
这是两套程序的有限计算证明，非外部评审或 Lean 形式化。

## 复算

需要支持 128 位整数的 GCC 或 Clang、Python 3.10+（仅标准库）。
在本目录下用 Bash：

~~~sh
set -euo pipefail
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
for name in search audit; do
    g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all "$name.cpp" -o "$tmp/$name"
    "$tmp/$name" | diff -u "$name.txt" -
done
python3 -B verify.py | diff -u report.json -
~~~

最后一行只做记录核对和任意精度的整数复算，不能替代前面两次穷举。
