"""Verify n >= 1278. The product obstruction and other rules are in products.md."""

from moments import verify_products
from resolution import verify_resolutions
from separation import check, separation_rule
from verify import ensure

# Sorted (grid degree, inactive count) pairs. Each entry bounds sum(E - C).
SURPLUS = {
    ((0, 0), (1, 4), (1, 4), (2, 4), (2, 8), (4, 4), (4, 4)): 8,
    ((0, 0), (1, 4), (1, 4), (2, 4), (3, 6), (3, 6), (4, 4)): 8,
    ((0, 0), (0, 4), (2, 4), (3, 6), (3, 6), (4, 4), (4, 4)): 6,
    ((0, 2), (0, 2), (2, 4), (3, 6), (3, 6), (4, 4), (4, 4)): 6,
    ((0, 2), (0, 2), (2, 5), (3, 4), (3, 6), (4, 4), (4, 4)): 2,
    ((0, 2), (0, 3), (2, 6), (3, 2), (3, 6), (4, 4), (4, 4)): 2,
    ((0, 2), (1, 3), (2, 6), (3, 2), (4, 4), (4, 4), (4, 4)): 2,
    ((0, 2), (0, 3), (2, 3), (2, 4), (2, 8), (4, 4), (4, 4)): 2,
}
EXCLUDED = {
    ((0, 2), (0, 4), (3, 2), (3, 4), (4, 4), (4, 4), (4, 4)),
    ((0, 3), (0, 3), (3, 2), (3, 4), (4, 4), (4, 4), (4, 4)),
}


def product_rule(par, deg, ng, a):
    # The two contraction cases are now paid for locally.
    ensure(par.transfer == 0, "the contraction term must be disabled")
    gain = separation_rule(par, deg, ng, a)
    if gain is None:
        return None
    shape = tuple(sorted(zip(deg, a)))
    if shape in EXCLUDED:
        return None
    return max(gain, par.tau * SURPLUS.get(shape, 0))


if __name__ == "__main__":
    verify_resolutions()
    verify_products()
    check("products/bound_", product_rule, 1278)
