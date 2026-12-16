# R2.H1：再排除几个大项

此前的 [R2 研究](../README.md) 确定了一个候选族：

$$
N_t=\frac{35730\cdot10^{12460+83338t}+1}{83339},\qquad t\ge0.
$$

如果某个 $t\ge2$ 使它成为素数，就能给 [A067599](https://oeis.org/A067599) 构造一个不动点。前两个下标已有真因子，[筛法补充](../progression-sieve/) 给出 $N_2$ 的真因子 5843。这里继续用底数 2 的费马检验证明合数，**没有提取这些大项的具体素因子**。

| 下标 t | 十进制位数 | 实算余数的指纹 | 若为素数必须得到的指纹 |
|---:|---:|---:|---:|
| 3 | 262474 | 11402606608672088982 | 8092451698652800496 |
| 4 | 345812 | 3748667645803106369 | 8092451698652800496 |
| 5 | 429150 | 13638562921630029927 | 8092451698652800496 |

结合真因子表，0 至 64 的 65 个下标里已有 **61 个**可排除。未排除的下标为 10、39、42、46；其中最小下标对应的数有 845840 位。

这仍然没有判定整个数列里究竟有没有素数，也没有给出一般不动点。一个未排除的下标不是素数证据。表中两列余数是为了方便比较完整模幂结果的短指纹；只看最后一行日志不能替代大整数运算。

## Exact calculation

Write $d=12460+83338t$, $D=83339$, and $N=N_t$. The program checks
$DN=35730\cdot10^d+1$, $N$ odd, and the claimed decimal width.
If $N$ is prime then

$$
2^{35730\cdot10^d}
=2^{D(N-1)+83338}
\equiv 2^{83338}\pmod N.
$$

Since $0<2^{83338}<N$ this is an equality test between ordinary
nonnegative residues. [fermat.cpp](fermat.cpp) starts at
$y=2^{35730}<N$. For each block of $b$ decimal places (4,096 except
possibly the last), replace $y$ by the least nonnegative residue
of $y^{10^b}$ modulo $N$. By induction, after $j$ places this is
exactly $2^{35730\cdot10^j}\bmod N$. At $j=d$ the full integer
residue differs from $2^{83338}$ in each reported run. In fact the
gcd of the difference with $N$ is 1. A match would be inconclusive,
never a primality certificate.

For diagnostics only, each step records the position $j$ and
the current $y$ reduced modulo $R=18446744073709551557$. Reduction
modulo $R$ is **not** performed inside the computation modulo $N$.
The implementation compares the full final integers. The production
computations were interrupted and continued from saved exact
hexadecimal states after checking their order, range and fingerprints.
For simplicity the supplied public replay always works from the
beginning. The risk of an incorrect saved state is not ruled out
by a checksum; a full replay avoids relying on those saved states.

## Reproduction

Use C++17 and GMP with the C++ headers (tested with GCC 14.2 and
GMP 6.3). Run in this directory. The first two commands only check
file consistency, the candidate construction, the reported indices
and the final fingerprint difference. They **do not** prove
compositeness without reproducing the exponentiation.

~~~sh
sha256sum -c SHA256SUMS
python3 -B inspect_logs.py | diff -u results.json -
g++ -O3 -std=c++17 fermat.cpp -lgmpxx -lgmp -o fermat
for file in t[345].txt; do
  i=$(printf '%s' "$file" | cut -c2)
  ./fermat "$i" > "replay-$i.txt" || exit 1
  diff -u "$file" "replay-$i.txt" || exit 1
done
~~~

For a second route [direct.cpp](direct.cpp) instead checks the
ordinary Fermat residue $a=2^{N-1}\bmod N$ in one call. It then
recovers the chain residue as $(a^D\cdot2^{83338})\bmod N$.
To compare the full outputs, save states in a **new empty directory**.
For example:

~~~sh
g++ -O3 -std=c++17 direct.cpp -lgmpxx -lgmp -o direct
mkdir chk3
./fermat 3 chk3 > replay-3.txt
diff -u t3.txt replay-3.txt
./direct 3 chk3/262474.hex
~~~

To check all saved state fingerprints after rerunning with all
corresponding directories, use
**python3 -B inspect_logs.py --states .**. Both C++ paths may
require hours of single-core time per index. They use the same GMP
arithmetic backend. The logs are reproducibility aids, not short
formally checked proofs.
