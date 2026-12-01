"""Independent interval coverage count: enumerate ordered pairs p<q.
Usage: python count_pairs.py FIRST LAST     (requires sympy)
"""
from array import array
from bisect import bisect_left, bisect_right
from math import isqrt
import sys
from sympy import isprime, sieve


def count(first, last):
    total = 0
    if last // 3 <= 100_000_000:
        lists = {1: array("I"), 3: array("I")}
        for q in sieve.primerange(3, last//3+1):
            lists[q % 4].append(q)
        for p in sieve.primerange(3, isqrt(last)+1):
            lo, hi = max(p+1, (first+p-1)//p), last//p
            if lo <= hi:
                qs = lists[4-p%4]
                total += bisect_right(qs, hi) - bisect_left(qs, lo)
    else:
        for p in sieve.primerange(3, isqrt(last)+1):
            lo, hi = max(p+1, (first+p-1)//p), last//p
            start = lo + ((4-p%4)-lo) % 4
            total += sum(isprime(q) for q in range(start, hi+1, 4))
    return total


if __name__ == "__main__":
    first, last = map(int, sys.argv[1:])
    print(count(first, last))
