"""Check the restrictions on g at n = 1272. See interval.md."""

from dataclasses import replace

import contraction
from cycle import correction
from excess import check_local
from patch import read_axes
from resolution import verify_resolutions
from ruling import read_ruling
from verify import BASE, ensure

# Both configurations in the extension of (37) have zero original charge.
CONTRACT = {
    ((0, 0), (1, 4), (1, 4), (2, 4), (2, 8), (4, 4), (4, 4)),
    ((0, 0), (1, 4), (1, 4), (2, 4), (3, 6), (3, 6), (4, 4)),
}
IMPOSSIBLE = {
    ((0, 4), (1, 0), (3, 6), (4, 0), (4, 4), (4, 4), (4, 4)),
    ((0, 0), (0, 4), (3, 5), (3, 6), (4, 4), (4, 4), (4, 4)),
    ((0, 0), (0, 5), (3, 4), (3, 4), (4, 4), (4, 4), (4, 4)),
}
# Additional units of sum(E-C), not additive with one another or earlier rules.
GAIN = {
    ((1, 4), (2, 4), (2, 4), (2, 4), (3, 6), (4, 0), (6, 0)): 6,
    ((0, 0), (1, 4), (2, 4), (3, 6), (4, 4), (4, 4), (4, 4)): 8,
    ((0, 0), (1, 4), (2, 4), (3, 5), (4, 4), (4, 4), (4, 4)): 4,
    ((0, 0), (1, 4), (2, 5), (3, 5), (4, 4), (4, 4), (4, 4)): 4,
    ((0, 0), (1, 5), (2, 4), (3, 5), (4, 4), (4, 4), (4, 4)): 4,
    ((1, 4), (1, 4), (2, 4), (2, 4), (2, 4), (4, 4), (6, 0)): 6,
    ((1, 4), (1, 4), (2, 4), (2, 4), (2, 8), (4, 0), (6, 0)): 6,
    ((2, 4), (2, 4), (2, 4), (2, 4), (2, 4), (6, 0), (6, 0)): 6,
    ((0, 0), (0, 4), (2, 4), (3, 4), (3, 6), (4, 4), (4, 4)): 6,
    ((0, 0), (0, 4), (3, 4), (3, 5), (4, 4), (4, 4), (4, 4)): 4,
    ((0, 0), (0, 4), (3, 5), (3, 5), (4, 4), (4, 4), (4, 4)): 4,
    ((0, 0), (2, 4), (2, 5), (2, 5), (4, 4), (4, 4), (4, 4)): 4,
    ((0, 0), (1, 6), (1, 6), (2, 4), (2, 4), (4, 4), (4, 4)): 2,
    ((0, 2), (0, 2), (2, 4), (3, 4), (3, 6), (4, 4), (4, 4)): 4,
    ((0, 0), (2, 4), (2, 4), (2, 6), (4, 4), (4, 4), (4, 4)): 8,
    ((0, 0), (0, 4), (3, 4), (3, 6), (4, 4), (4, 4), (4, 4)): 14,
}


def interval_rule(par, deg, ng, a):
    gain = correction(par, deg, ng, a)
    if gain is None:
        return None
    shape = tuple(sorted(zip(deg, a)))
    if shape in IMPOSSIBLE:
        return None
    if (sorted(deg) == [0, 0, 3, 3, 4, 4, 4] and shape[:2] == ((0, 2), (0, 3))
            and sum(a) == 25):
        return None
    if shape in CONTRACT:
        ensure(gain == 0, "overlapping charges")
        return 3 * par.transfer
    return max(gain, par.tau * GAIN.get(shape, 0))


def check(side, g, direction):
    prefix = f"interval/{side}_"
    transfer = int((BASE / f"{prefix}rate.txt").read_text(encoding="ascii"))
    par = replace(read_ruling(prefix, use_clique=True), use_patch=True,
                  axes=read_axes(prefix), transfer=transfer)
    ensure(0 <= par.transfer <= 2 * par.tau, "contraction multiplier")
    check_local(par, prefix, point_rule=interval_rule)
    q = par.eta + 6 * par.tau
    slope = 9 * par.alpha - 18 * q
    gap = 9 * par.alpha * g + 99 * par.beta - 2 * q * (1272 - 2079 + 9 * g)
    ensure(q > 0 and gap > 0 and slope * direction > 0, "affine test")
    print(f"{side}: Q = {q}, gap at g = {g} is {gap}, slope {slope}")


def main():
    verify_resolutions()
    contraction.main()
    check("low", 91, -1)
    check("high", 93, 1)
    ensure(2 * (1272 - 2079 + 9 * 92) == 42, "remaining excess")
    print("If n = 1272, then g = 92 and D = 42.")


if __name__ == "__main__":
    main()
