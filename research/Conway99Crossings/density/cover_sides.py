"""Cross-check the side inequalities (3) in cover.md on every row signature."""
from itertools import combinations_with_replacement, product

from cover import PROFILES, internal


def check():
    # A signature is (own column, negative in 0i, negative in 0j).
    # Condition (2) says the latter two bits sum to at most the first entry.
    rows = [(r, a, b) for r in range(3) for a, b in product(range(2), repeat=2)
            if a+b <= r]
    tested = allowed = 0
    for block in combinations_with_replacement(rows, 4):
        profile = tuple(r for r, a, b in block)
        if profile not in PROFILES:
            continue
        edges = 4-sum(profile)//2
        s = profile.count(0)
        u = sum(a for r, a, b in block if r == 1)
        v = sum(b for r, a, b in block if r == 1)
        predicted = {(x, y) for x, y in product(range(3), repeat=2)
                     if x+y in (0, edges) and (x == y == 1) == s
                     and u <= 2*x-s and v <= 2*y-s}
        actual = internal(block)
        if predicted != actual:
            raise ValueError((block, predicted, actual))
        tested += 1
        allowed += len(actual)
    if (tested, allowed) != (134, 132):
        raise ValueError("check side census")
    print(f"{tested} signatures, {9*tested} trials, {allowed} allowed")


if __name__ == "__main__":
    check()
