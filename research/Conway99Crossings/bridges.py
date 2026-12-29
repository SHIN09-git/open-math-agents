"""Count split mate pairs across two degree thresholds. See bridges.md."""

from dataclasses import replace

from cuts import read_rules
from excess import check_local
from moments import verify_products
from patch import read_axes
from redfree import census
from resolution import verify_resolutions
from ruling import read_ruling
from verify import BASE, ensure


def singles(deg, ng, a, threshold):
    """A lower bound on sides with exactly one split pair of degree <= threshold."""
    active = [i for i in range(7) if deg[i] <= threshold and a[i]]
    if not active:
        return 0
    total = sum(a[i] for i in active)
    best = max(0, 2 * max(a[i] for i in active) - total)
    if len(active) == 2 and active[0] in ng[active[1]]:
        # The matchings based on these two lines give at least two singles.
        # All other nonempty sides use one or two members of the class.
        best = max(best, 2 + total % 2)
    return best


def verify(prefix):
    rule, weight = read_rules(prefix)
    par = replace(read_ruling(prefix, use_clique=True), use_patch=True,
                  axes=read_axes(prefix), odd_weight=weight, limit_marks=True)
    c = int((BASE / f"{prefix}split.txt").read_text(encoding="ascii"))
    ensure(not any(par.bonus), "unused sides must not also fund a triple")
    ensure(0 <= c <= par.b, "degree zero versus degree one")
    for label in (2, 3, 4, 7):
        ensure(2 * c <= par.b + par.u[label], "mixed pair capacity", label)

    def addition(deg, ng, a):
        return c * (singles(deg, ng, a, 0) + singles(deg, ng, a, 1))

    check_local(par, prefix, point_rule=rule, point_addition=addition)
    q = par.eta + 6 * par.tau
    gap = 99 * par.beta + 2 * q * (2079 - 1311)
    ensure(q > 0 and par.alpha == 2 * q and gap >= 0, "summation")
    print(f"Q = {q}, gap at n = 1311 is {gap}, hence n >= 1314 by divisibility by 3.")


if __name__ == "__main__":
    print("Assume no line on six grids. Check clique/ and density/ separately.")
    verify_resolutions()
    verify_products()
    census()
    verify("bridges/bound_")
    print("If there is no red line, n >= 1314.")
