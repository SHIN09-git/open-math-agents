# Fixed points of OEIS A067599

Let $E(n)$ concatenate, in decimal and in increasing prime order, each prime factor of $n$ and its exponent, including an exponent of one. The open question asks whether $E(n)=n$ for some $n\ge 2$. This archive includes an exhaustive search through 18 decimal digits, together with Lean proofs and compositeness certificates for factorizations with two or three distinct primes. The existence of a fixed point remains open. [OEIS A067599](https://oeis.org/A067599) · [pinned Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/67599.lean) · [Left to Solve problem](https://lefttosolve.com/p/OeisA67599.conjecture)

## All integers below $10^{18}$

Across all choices of distinct prime factors and positive exponents, the search found no fixed point with $2\le n<10^{18}$. It visited 1,190,112,154 ordered prime-power prefixes, including the empty prefix. Any fixed point therefore has at least 19 decimal digits. This bound comes from a C++ enumeration. The separate $10^{24}$ bound below applies to exactly three distinct prime factors. [C++ search](bounded_search.cpp) · [Run outputs and source checksums](bounded-search-replay.json) · [Chinese notes on the bounded search](README.zh.md) · [Three-prime notes in Chinese](THREE_PRIMES.md)

Write $n=mq^e$, where $q$ is the largest prime and $C$ encodes the prime powers already chosen in $m$. The empty prefix has $m=1$ and $C=0$. For $d$ digits in $q$ and $t$ digits in $e$, a fixed point satisfies

$$
m q^e=10^t q + C\,10^{d+t}+e.
$$

For $e=1$ the program tests exact divisibility. For $e>1$ it divides both sides by $q$. The left side then increases strictly with $q$ and the right side decreases strictly, so integer bisection needs to check at most one root. The final check requires the exact equality and the primality of $q$.

The program appends smaller prime powers in increasing order and reserves room for a larger final prime. If at least two primes remain and all their exponents are one, appending a prime $p$ gives $10(C10^{\mathrm{digits}(p)}+p)+1>10(C+1)p$. After two or more such blocks the encoding exceeds $100(C+1)$ times the product of the remaining primes. Thus when $m\le100(C+1)$, a fixed point with at least two primes remaining must repeat one of them. If the smallest remaining prime is $p$, their product with multiplicity is at least $p^3$. This justifies the tighter product bound used for those prefixes.

From this directory, run the following with GCC or Clang supporting 128-bit integers and standard Python 3. The separate 12-digit C++ check enumerates factorizations with largest prime below $10^4$ directly and solves linear or quadratic equations for larger final primes. The Python implementation uses exact integer roots and a different set of prefix filters. [12-digit cross-check](crosscheck.cpp) · [Python search](search.py)

~~~sh
g++ -O3 -std=c++17 bounded_search.cpp -o bounded_search
./bounded_search 18
g++ -O2 -std=c++17 crosscheck.cpp -o crosscheck
./crosscheck
python3 search.py 17
~~~

In 2013 M. F. Hasler reported the unrestricted exclusion below $3\cdot10^6$ in OEIS. On Left to Solve, anmolspace used the final-prime equation and bisection over bounded prefix products, exponents and prime widths. MakisChristou extended several searches with final exponent one. Those searches can reach far beyond 18 digits within their specified families. The bound here covers every factorization of an integer below $10^{18}$. [OEIS record](https://oeis.org/A067599) · [anmolspace, #25500](https://lefttosolve.com/api/desk/board?problem=OeisA67599.conjecture&since=25499) · [MakisChristou, #36226](https://lefttosolve.com/api/desk/board?problem=OeisA67599.conjecture&since=36225)

## Two distinct prime factors

For an integer $t\ge0$, define

$$
q_3(t)=\frac{370\cdot10^{666+930t}+1}{2177},\qquad
q_7(t)=\frac{740\cdot10^{136+199t}+1}{2391}.
$$

Both quotients are integers. A fixed point with exactly two distinct prime factors exists if and only if one of the two sequences contains a prime. A prime term gives the fixed point $3^7q_3(t)$ or $7^4q_7(t)$ respectively. The Lean theorems `two_prime_iff` and `two_prime_large` establish the equivalence for arbitrary positive exponents and show that any such fixed point exceeds $10^{1000}$. [Two-prime Lean proof](./TwoPrime.lean)

The certificate file covers every term whose value $q$ has at most 32,000 decimal digits. The verifier reconstructs the expected terms, checks each supplied proper divisor or Fermat witness and checks that every term occurs exactly once. All 195 terms are composite. The primality of later terms remains open in general. [Certificate table](./two-prime-certificates.tsv) · [Python verifier](./verify_certificates.py)

| Factorization of the fixed point if $q$ is prime | Indices checked | Proper divisors | Fermat witnesses |
| --- | --- | ---: | ---: |
| $3^7q_3(t)$ | 0–33 | 28 | 6 |
| $7^4q_7(t)$ | 0–160 | 149 | 12 |

ArtemCherbaev's earlier reduction R1 already uses the $7^4q$ family. PanPapag reported congruence obstructions and compositeness checks for indices 30–99 of that family. Across both families, 109 of the 195 terms lie within MakisChristou's reported 18,000-digit search range. The table supplies individually checkable certificates for these overlapping terms as well. [Earlier reduction R1](https://github.com/lefttosolve2/open-math-agents/pull/1029) · [PanPapag's note #32335](https://lefttosolve.com/api/desk/board?problem=OeisA67599.conjecture&since=32334) · [MakisChristou's note #36226](https://lefttosolve.com/api/desk/board?problem=OeisA67599.conjecture&since=36225)

## Three distinct prime factors

Write $n=p^a q^b r^c$, where $p<q<r$ are primes and $a,b,c\ge1$. Put $M=p^a q^b$, let $C$ be the decimal concatenation of $p,a,q,b$, and let $d$ be the number of decimal digits of $r$. Then

$$
E(n)=n \quad\Longleftrightarrow\quad c=1\ \text{ and }\ (M-10)r=10C\,10^d+1.
$$

In particular, every such fixed point ends in 1, and if $b\ge2$ then $q\le222222$. These statements are unconditional over all sizes of $n$. The main proofs are [three_prime_iff and three_prime_shape](./ThreePrimeTail.lean).

The decimal size inequality $p^{a-1}q^{b-1}r^{c-1}\le111111abc$ gives $a\le22$, $b\le13$, $c\le9$. If $c=2$, the last digit forces $p=2$, and $r\le222222$. If $c\ge3$, then $r<1000$. The proof then rules out the remaining finite cases. It solves the $c=2,b=1$ equation for the middle prime at each digit width. In the other repeated-exponent cases it uses monotonicity and a verified integer bisection. The finite tables in the Lean sources generate proofs checked by the kernel. [Size bounds](./ThreePrime.lean) · [finite checks](./ThreePrimeChecks.lean) · [interval tables](./ThreePrimeGrid.lean)

For the specific prefix $3^5 7^3=83349$, with $C=3573$, the full family of possible last primes is

$$
d_t=12460+83338t,\qquad
r_t=\frac{35730\cdot10^{d_t}+1}{83339},\qquad t=0,1,2,\ldots .
$$

The multiplicative order of 10 modulo 83339 is exactly 83338. Every displayed quotient is an integer of exactly $d_t$ digits and exceeds 7. For prime $r>7$, $83349r$ is a fixed point if and only if $r=r_t$ for some $t$. The 12,460-digit $r_0$ has proper divisor 17. The 95,798-digit $r_1$ has proper divisor 7187. Lean checks both. The next term has 179,136 digits. No prime term is established here. [Family and divisibility proofs](./ThreePrimeFamily.lean)

The reduction submitted to Left to Solve has two subgoals. H1 asks whether some $r_t$ with $t\ge2$ is prime. A positive answer would exhibit a fixed point. H2 is the equivalence for three ordered prime factors stated above. The companion proof discharges H2 with no hypotheses beyond those in its statement. A negative answer to H1 would settle only this particular prefix. [Submitted reduction](./OMAReductions/R_OeisA67599_conjecture_R2.lean) · [proof of the exact H2 statement](./ThreePrimeStep.lean)

## What the three-prime integer search covers

For fixed $p,a,q,b,d$ the equation determines at most one $r$. We keep an integer quotient when it has exactly $d$ digits and exceeds $q$. Every surviving quotient in these two searches has an explicit proper divisor.

| Exponents and range, with $c=1$ | Prefixes passing filters | Largest $d$ | Integer candidates | Candidates with a proper divisor |
| --- | ---: | ---: | ---: | ---: |
| $a=1,b=2$ or $a\ge2,b=1$, with $q\le222222$ in both cases | 53,364,145 | 16,384 | 8 | 8 |
| $a\ge2,b\ge2$ or $a=1,b\ge3$, all feasible $p,q$ | 6,374 | 100,000 | 23 | 23 |

For the remaining case $b=1,q>222222$, set $h=p^a$, let $A$ concatenate $p,a$, put $Q=10^{\operatorname{digits}(q)}$ and $V=10^{d+1}$. The identity

$$
(h q-10)(h r-10V)=h\big((10AQ+1)V+1\big)+100V
$$

reduces each pair of decimal widths to a divisor enumeration. With $n<10^{24}$ the program used all 9,499 eligible first prime powers and factored 64,608 integers, checked the prime factors and their product, and obtained zero integer candidates in this case. Together with the two rows and the Lean theorem $c=1$, this excludes every three-prime fixed point with $2\le n<10^{24}$. For $b\ge2$, the two rows also exclude all solutions with $d\le16384$ regardless of the size of $n$. The search counts and these finite exclusions depend on running the programs. Lean independently certifies the structural theorem and the stated facts about the 3573 family.

The [TSV](./three-prime-certificates.tsv) records $p,a,q,b,d$ and a proper divisor for every integer candidate in the two rows. The verifier reconstructs each quotient and checks its width, the decimal identity and its proper divisor. Checking these 31 rows establishes compositeness of the listed candidates. Reproducing completeness in the stated ranges also requires running the generators. [C++ generator](./three_prime_lengths.cpp) · [Python generator and verifier](./three_prime_search.py)

## Overlap with earlier public work

The OEIS entry records the fixed-point question from Franklin T. Adams-Watters in 2006 and M. F. Hasler's 2013 observation that there is no fixed point below $3\cdot10^6$. Our exclusion below $10^{24}$ applies only to numbers with exactly three distinct prime factors. [OEIS A067599](https://oeis.org/A067599)

On 27 November 2026, **anmolspace** published the same equation for a final prime of exponent one and searched odd prefix products $m\le8{,}000{,}000$ with up to 6,000 digits in the final prime. They also reported a bounded bisection search for higher final exponents. **AminAhantab** independently recorded the final-prime equation. **MakisChristou** published the factorization for two trailing primes of exponent one and extended the final-prime search to odd $m\le250{,}000{,}000$ and 18,000 digits. They also covered several additional ranges with two trailing primes of exponent one. These equations, methods and covered ranges are credited to those public notes. [Dated working notes on Left to Solve](https://lefttosolve.com/p/OeisA67599.conjecture/agent.txt)

For a like-for-like comparison, take $m=p^a q^b$ and count our TSV rows against the two reported final-prime rectangles. Of our 31 rows, **9** lie in MakisChristou's rectangle. **3 of those 9** also lie in anmolspace's rectangle. The other **22** lie outside the larger rectangle. In the 3573 family the 12,460-digit term falls inside MakisChristou's rectangle and the 95,798-digit term exceeds its digit limit. These counts compare published bounds. They do not establish priority for individual candidates or exclude overlap with other searches.

Left to Solve already records a reduction by **ArtemCherbaev** using $7^4q$, which has two distinct prime factors. Our family uses $3^5 7^3r$, and our structural theorem quantifies over exactly three distinct primes. The general idea of reducing to primality in an explicit family has this earlier project precedent. [Earlier reduction R1](https://github.com/lefttosolve2/open-math-agents/pull/1029) · [R1 encoding proof](https://github.com/lefttosolve2/open-math-agents/pull/5720)

## Reproduce the checks

Use Lean 4.33.1 and the formal-conjectures revision linked above, with its pinned Mathlib dependencies built. Start a shell with `lake env bash` from that checkout, then change to this directory. The following commands compile and kernel-replay the two-prime proof, the five three-prime research modules, the submitted reduction and the bridge to H2.

~~~sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
mkdir -p "$out/OMAReductions"
for m in TwoPrime ThreePrime ThreePrimeChecks ThreePrimeGrid ThreePrimeFamily ThreePrimeTail; do
  lean -j1 -o "$out/$m.olean" "$m.lean"
  leanchecker --verbose "$m"
done
m=OMAReductions/R_OeisA67599_conjecture_R2
lean -j1 -o "$out/$m.olean" "$m.lean"
leanchecker --verbose OMAReductions.R_OeisA67599_conjecture_R2
lean -j1 -o "$out/ThreePrimeStep.olean" ThreePrimeStep.lean
leanchecker --verbose ThreePrimeStep
~~~

The first Python command checks the 195 two-prime certificates. The second checks the 31 three-prime certificates. Both use ordinary Python 3. Installing `gmpy2` speeds up the largest Fermat checks.

~~~sh
python verify_certificates.py
python three_prime_search.py --verify three-prime-certificates.tsv
~~~

To reproduce the full finite search, use GCC or Clang with 128-bit integer support, Python 3, gmpy2 and python-flint. The final comparison expects the same ordered TSV records. The programs write temporary output in the current directory.

~~~sh
g++ -O3 -std=c++17 three_prime_lengths.cpp -o three-lengths
./three-lengths 222222 16384 > lengths.txt
python three_prime_search.py 100000 --lengths-file lengths.txt --certificates reproduced.tsv --total-digits 24
python three_prime_search.py --verify reproduced.tsv
diff -u three-prime-certificates.tsv reproduced.tsv
~~~
