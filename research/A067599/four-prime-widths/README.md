# 四个不同素因子：倒数第二个指数不能是 7

沿用[上一步的记号](../four-prime/proof.md)，把不动点写成
`p^a q^b r^c s^d`，素数递增。

- 上一步得到 `d=1, c≤7`。这里排除 `c=7`，把上限降至 **6**。
- `c=4,5,6` 时，3,531 个经过初筛的前缀分别只剩 207、12、2 个未排除的前缀类。相应的最后一个素数至少有 **8,981,919、199,409,526、317,789,984 位**。
- 两个 `c=6` 候选族的公式和必要同余条件见[证明第 4 节](proof.md)。没有断言其中任何一项是素数。这里不处理 `c≤3`，也没有宣称解出一般不动点问题。

Python 3.10+，验证只需标准库。程序重建前缀范围，逐条复核不相容性、精确周期、整类排除和 39 个有限真因子。无需相信发现证书的软件，也无需打印几亿位的商。

```sh
sha256sum -c SHA256SUMS
python3 -B verify.py | diff -u certificate.txt -
```

Optional: regenerate the width records from scratch with SymPy 1.14.0.

```sh
python3 -B regenerate.py | cmp - widths.txt
```

[Proof and file formats](proof.md) · [Width certificates](widths.txt) · [Initial divisor witnesses](factors.txt).
This is a computer-assisted result, not a Lean proof.
