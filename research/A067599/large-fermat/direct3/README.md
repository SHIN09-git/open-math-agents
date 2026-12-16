# R2.H1：第 3 项的第二条复算路径

上一级在下标 3 的分块模幂出现过断点续算。为去掉对中间状态的依赖，这次另用普通费马指数从头计算，不读任何中间状态。

Let $N=(35730\cdot10^{262474}+1)/83339$. The [ordinary replay](../direct.cpp)
computes $a=2^{N-1}\bmod N$ without resuming, checks $a\ne1$, and forms
$b=(2^{83338}a^{83339})\bmod N$. The latter is compared as a full
integer to the final hexadecimal state of the [block run](../t3.txt).
The comparison passed. The Fermat failure
$a\ne1$ proves compositeness; it does not extract a divisor.

Run from this folder with GCC, C++17 and GMP, using a new directory:

~~~sh
set -eu
sha256sum -c SHA256SUMS
g++ -std=c++17 -O3 ../fermat.cpp -lgmpxx -lgmp -o block
g++ -std=c++17 -O3 ../direct.cpp -lgmpxx -lgmp -o ordinary
mkdir states
./block 3 states > block.txt
diff -u ../t3.txt block.txt
sha256sum states/262474.hex
./ordinary 3 states/262474.hex > fresh.txt
diff -u result.txt fresh.txt
~~~

The final state (lowercase hexadecimal without leading zeros, then LF)
has SHA-256
**215ab7ff7fb2afe89743dbab14c9eb3515c9a9a84841a838939e6711275da566**.
The printed ordinary and chain entries are fingerprints modulo
18446744073709551557. Checksums alone do not verify the arithmetic;
both exponentiations take substantial time. Both use GMP. This is
a different exponent path, not independent external review or
formal verification. Only index 3 is checked here.
