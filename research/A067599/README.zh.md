# OEIS A067599 的不动点

恰有三个不同质因数的推导、Lean 证明和搜索结果见[三质因数研究记录](THREE_PRIMES.md)。

2026 年 11 月 29 日，两质因数的 Lean 证明、195 条合数证书及核验程序已补入 SHIN09-git 的 A067599 公开研究分支，与三质因数的材料同目录。Lean 4.33.1 内核重放通过，195 条证书也已逐条重算。[公开证明](https://github.com/SHIN09-git/open-math-agents/blob/42c6a84a08ae41738908fecc3785683dd6d7bf55/research/A067599/TwoPrime.lean) · [合数证书与复现说明](https://github.com/SHIN09-git/open-math-agents/tree/42c6a84a08ae41738908fecc3785683dd6d7bf55/research/A067599#two-distinct-prime-factors)

截至 2026 年 11 月 27 日，本次没有找到满足条件的整数，也没有证明全局无解。数列把质因数从小到大排列，逐个拼接质因数和它的指数，包括指数 1。例如，24 的编码是 2331。[OEIS 原题](https://oeis.org/A067599) · [项目采用的 Lean 定义](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/67599.lean)

## 已证明的结论

对每个至少为 2 的无平方因子整数，编码都严格大于原数。质数的正整数次幂也不可能等于自己的编码。这两个结论都没有位数限制。

设原数恰有两个不同的质因数。Lean 证明，在这个范围内存在解，当且仅当下面两个序列至少有一个质数项。参数 $t$ 取非负整数。

| 原数的形式 | 较大的质因数 $q$ |
| --- | --- |
| $3^7q$ | $(370\cdot10^{666+930t}+1)/2177$ |
| $7^4q$ | $(740\cdot10^{136+199t}+1)/2391$ |

两个商对所有这些参数都是整数。任意一项一旦为质数，将它乘上左列对应的质数幂就得到原题的解。项目已有工作给出了 $7^4q$ 这个方向。[项目归约记录](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1029)

推导用到了末尾的十进制位。写 $n=p^kq$，其中 $p<q$，用 $C$ 表示把 $p$ 和 $k$ 拼起来所得的数，用 $d$ 表示 $q$ 的位数。若编码等于原数，就有 $(p^k-10)q=10C\cdot10^d+1$。由位数上下界可以得到 $10C+10<p^k\le100C+10$。再利用整除条件，只剩 $3^7$ 和 $7^4$。如果较大的质因数出现两次或更多次，幂次的增长会把两个指数和质因数限制在有限范围内，Lean 检查了这个范围。

`TwoPrime.lean` 直接导入项目原题。主要定理是 `two_prime_iff`。定理 `two_prime_large` 还证明了，任何恰有两个不同质因数的解都大于 $10^{1000}$。文件末尾的公理检查只列出 Lean 和 Mathlib 通常使用的 `propext`、`Classical.choice` 和 `Quot.sound`。Lean 自带的 `leanchecker` 已重放本文件的声明。

## 有限计算

所有整数的这项下界来自 C++ 穷举。OEIS 收录了 Hasler 对 $3\cdot10^6$ 以下的检查。anmolspace 此前已用末质因数方程检查有界的前缀和指数，MakisChristou 扩大了末指数为 1 的搜索范围。本次检查以整个整数 $n<10^{18}$ 为界，覆盖任意个不同质因数和所有可行指数。willtucker42 还独立公开了素数幂和无平方因子整数的排除结果。[OEIS 记录](https://oeis.org/A067599) · [anmolspace 的搜索](https://lefttosolve.com/api/desk/board?problem=OeisA67599.conjecture&since=25499) · [MakisChristou 的搜索](https://lefttosolve.com/api/desk/board?problem=OeisA67599.conjecture&since=36225) · [素数幂和无平方因子的结果](https://lefttosolve.com/api/desk/board?problem=OeisA67599.conjecture&since=533385)

| 检查范围 | 结果和复核方式 |
| --- | --- |
| 全部整数 $2\le n<10^{18}$ | C++ 程序检查了 1,190,112,154 个质因数分解前缀，未发现解。Python 搜索也覆盖到 $10^{17}$ 以下。 |
| 上表两个序列中 $q$ 不超过 32,000 位的全部项 | 以 $3^7$ 为前缀的序列有 34 项，以 $7^4$ 为前缀的序列有 161 项。195 项全是合数。177 项附有非平凡因子，18 项附有费马小定理反例。 |

C++ 程序按前缀和末尾质因数穷举。前缀的乘积记为 $m$，若末尾质因数为 $q$、指数为 $e$，固定两者的位数后，就得到形如 $mq^e=sq+b$ 的方程，其中 $b>0$。当 $e=1$ 时直接整除。当 $e>1$ 时，两边除以 $q$，左侧随 $q$ 严格递增，右侧严格递减，因此可以用二分搜索检查唯一可能的整数根。程序对候选根重新检查原等式和素性。

`two-prime-certificates.tsv` 给出每一项的参数和合数证据。`verify_certificates.py` 会从公式重新计算整数，并检查是否漏项或重复。费马证据逐项检查底数 $b$ 与 $q$ 互质且 $b^{q-1}\not\equiv1\pmod q$，足以确定该项为合数。32,000 位的结果由整数计算复核。Lean 文件中的数值下界为 $10^{1000}$，适用于恰有两个不同质因数的解。

## 复现

从本目录可直接运行 C++ 和 Python 的全整数搜索。2026 年 12 月 1 日重新编译了主程序和小范围交叉检查程序。每项复算的标准输出和源码摘要保存在[复算记录](bounded-search-replay.json)中。

~~~sh
g++ -O3 -std=c++17 bounded_search.cpp -o bounded_search
./bounded_search 18
g++ -O2 -std=c++17 crosscheck.cpp -o crosscheck
./crosscheck
python3 search.py 17
~~~

如需复核两质因数的 Lean 证明，请使用 Lean 4.33.1 和上游提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，按[英文说明](README.md#reproduce-the-checks)构建并回放证明。在本目录运行 `python3 verify_certificates.py` 可核验 195 项合数证书。

证书复核程序只需 Python 标准库。安装 `gmpy2` 可加快较大的模幂计算。
