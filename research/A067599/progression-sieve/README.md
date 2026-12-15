# A067599：三素数构造里，哪些下标肯定不行？

[原归约 R2.H1](https://github.com/lefttosolve2/open-math-agents/pull/24773) 想找到一个下标至少为 2 的素数项，从而给十进制分解编码构造不动点。这里向前推进的是**排除范围**，没有找到素数，也没有证明不存在。

- 最早允许的第 2 项有 179,136 位，能被 5843 整除。下标 0 到 64 中，表里给出了 58 项的真因子。
- 不限高度，22,421 条可直接验算的周期同余类覆盖超过 **75.35%** 的下标。也就是说，至少这么多下标可以确定排除；这不是从抽样频率外推。
- 不用假设，还能证明存在任意长的连续合数段，甚至能要求每项都有任意指定数量以上的**不同**素因子。
- **另加** Järviniemi–Teräväinen 论文明确的 GRH 与假设 1.2，可把他们的二阶矩计算反射到这个带系数的数列，得到素数下标的密度为零。密度为零不等于一个都没有。

[证明与文献](proof.md) · [真因子表](factors.txt) · [复算程序](sieve.py)

Run locally with Python 3.10+ and NumPy (tested: 3.12, NumPy 2.3.5):

```sh
sha256sum -c SHA256SUMS
python3 -B sieve.py | diff -u certificate.txt -
```

Only the unconditional finite cover and proper divisors are checked
by the program. The recurrence and conditional statements are analytic
derivations, not Lean proofs.
