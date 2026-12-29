"""Verify n >= 1275 by a single grid-independent certificate. See separation.md."""

from dataclasses import replace

import contraction
from excess import check_local
from interval import interval_rule
from patch import read_axes
from resolution import verify_resolutions
from ruling import read_ruling
from verify import BASE, ensure

# These are lower bounds on the surplus over the original line charges.
GAIN = {
    ((0, 2), (0, 2), (2, 6), (3, 4), (3, 6), (4, 4), (4, 4)): 2,
    ((0, 0), (2, 4), (2, 4), (2, 5), (4, 4), (4, 4), (4, 4)): 4,
}
SEPARATED = ((0, 2), (0, 4), (3, 2), (3, 6), (4, 2), (4, 4), (4, 4))


def separation_rule(par, deg, ng, a):
    gain = interval_rule(par, deg, ng, a)
    if gain is None:
        return None
    shape = tuple(sorted(zip(deg, a)))
    if shape == SEPARATED:
        return None
    return max(gain, par.tau * GAIN.get(shape, 0))


def check(prefix, point_rule, bound, *, odd_weight=0, limit_marks=False):
    transfer = int((BASE / f"{prefix}rate.txt").read_text(encoding="ascii"))
    par = replace(read_ruling(prefix, use_clique=True), use_patch=True,
                  axes=read_axes(prefix), transfer=transfer, odd_weight=odd_weight,
                  limit_marks=limit_marks)
    ensure(0 <= transfer <= 2 * par.tau, "contraction multiplier")
    check_local(par, prefix, point_rule=point_rule)
    q = par.eta + 6 * par.tau
    ensure(q > 0 and 2 * q == par.alpha, "grid cancellation")
    gap = 99 * par.beta + 2 * q * (2079 - (bound - 3))
    ensure(gap >= 0 and bound % 3 == 0, "strict inequality and divisibility")
    print(f"Q = {q}, gap at n = {bound - 3} is {gap}, hence n >= {bound}.")


if __name__ == "__main__":
    verify_resolutions()
    contraction.main()
    check("separation/bound_", separation_rule, 1275)
