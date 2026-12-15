# 四素数不动点：倒数第二个指数为 3 时

在[上一步](../four-prime-widths/proof.md)以外，再处理 `p^a q^b r^3 s`。最后一个素数 `s` 必须有 **至少 6,562,317 位**。直到 16,777,215 位，2,112,301 个合格前缀只有 63 组能整除，其中 59 组给出真因子，另 4 组仍未排除，不能把它们称为素数。

结合指数 4 以上的结果，凡倒数第二个指数 **至少为 3**，末素数都至少要有 6,562,317 位。这里不处理指数 1、2，也不声称找到了不动点。

[完整推导](proof.md) · [63 组整除](matches.txt) · [59 组真因子](factors.txt)

Fast verification of listed matches and proper divisors only (Python 3.10+):

```sh
sha256sum -c SHA256SUMS
python3 -B verify_matches.py | diff -u certificate.txt -
```

For **completeness**, also run the exhaustive scan (GCC/Clang with
unsigned 128-bit support, one CPU core, several minutes on the test machine):

```sh
g++ -O3 -std=c++17 scan.cpp -o scan
./scan > reproduced.txt && cmp matches.txt reproduced.txt
```

The scan uses only integer arithmetic and reads no external data.
