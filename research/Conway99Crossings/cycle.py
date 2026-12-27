"""Verify the bound n >= 1269 using the reductions in balance.md."""

from collections import Counter
from dataclasses import replace
from itertools import combinations, product

from excess import charge, check_local, extra
from patch import read_axes
from ruling import read_ruling
from verify import ensure

OMEGA = 210330
# (degree, inactive count), sorted as a multiset. See cycle.md, (26) and (31).
SIX_UNITS = [
    [(0, 0)] + [(2, 4)] * 3 + [(4, 4)] * 3,
    [(0, 0), (1, 4), (2, 4), (2, 4), (3, 6), (4, 4), (4, 4)],
    [(0, 0), (0, 4), (2, 4), (2, 4), (2, 8), (4, 4), (4, 4)],
]
IMPOSSIBLE = [(0, 0), (0, 4), (3, 4), (3, 4)] + [(4, 4)] * 3


def blocked(triple, deg, ng):
    """True when no assignment of outside lines passes all three rules."""
    outside = set(range(7)) - set(triple)
    options = []
    for i in triple:
        options.append([w for w in ng[i] & outside
                        if all(ng[w] - {i, j} for j in triple if j != i)])
    return not any(all(deg[w] <= 2 or picked.count(w) == 1 for w in picked)
                   for picked in product(*options))


def fails_partners(deg, ng, a, e, paid, small, special, diff):
    """Test the necessary conditions for E_i = C_i on all seven lines."""
    mixed = [{j for j in ng[i] if deg[i] + deg[j] + 9 > e} for i in range(7)]
    required = small | special
    if diff == 0:
        required |= {i for i in paid if 12 - 2 * deg[i] - a[i] == 2}
    if not required:
        return False
    available = paid | {
        i for i in range(7)
        if 0 < a[i] < 12 - 2 * deg[i] and (a[i] != 4 or deg[i] <= 1)
    }
    demand = Counter()
    for i in required:
        options = available & mixed[i]
        if len(options) == 2:
            demand.update(options)
    if any(j not in paid and count + 2 > 12 - 2 * deg[j] - a[j]
           for j, count in demand.items()):
        return True

    while True:
        keep = (paid - required) | {
            i for i in available
            if len(available & mixed[i]) >= (4 if a[i] == 4 and i not in paid else 2)
        }
        if not required <= keep:
            return True
        if keep == available:
            break
        available = keep

    # A line of type (3,4) cannot be forced to use the two other
    # members of a triangle of nonedges if both are small.
    for i in special:
        pool = available & mixed[i]
        for j, k in combinations(pool & small, 2):
            if j in ng[k] and (len(pool) == 2 or
                               len(mixed[j] & available) == len(mixed[k] & available) == 2):
                return True
    return False


def correction(par, deg, ng, a):
    gain = extra(par, deg, ng, a)
    if gain is None:
        return None
    e = sum(deg) // 2
    diff = sum(a) - 2 * (21 - e)
    fees = [charge(6 - d, v) for d, v in zip(deg, a)]
    paid = {i for i, fee in enumerate(fees) if fee}
    special = {i for i in paid if (deg[i], a[i]) == (3, 4)}
    twos = {i for i, v in enumerate(a) if v == 2}
    small = twos - paid

    bad = False
    for triple in combinations(twos, 3):
        if all(i in ng[j] for i, j in combinations(triple, 2)):
            if any(deg[i] > 2 for i in triple):
                return None
            bad |= blocked(triple, deg, ng)

    shape = sorted(zip(deg, a))
    if shape == IMPOSSIBLE:
        return None
    if sorted(deg) == [0, 0, 3, 3, 4, 4, 4] and shape[:2] == [(0, 2), (0, 2)]:
        return None
    if shape in SIX_UNITS:
        gain = max(gain, 6 * par.tau)
    if diff and len(paid) == 1 and special:
        gain = max(gain, 4 * par.tau)
    if diff and all(not (ng[i] & paid) for i in paid):
        gain = max(gain, 2 * par.tau)
    if bad or fails_partners(deg, ng, a, e, paid, small, special, diff):
        gain = max(gain, 2 * par.tau)
    gain = max(gain, par.tau * (2 * diff - sum(fees)))

    # The dynamic program uses (eta - omega) D_p. Restore the unused
    # portion of the upper bound in (23). This correction is nonnegative.
    capacity = sum(2 - sum(a[j] < 4 for j in ng[i])
                   for i in twos if deg[i] <= 2 and all(a[j] for j in ng[i]))
    return gain + OMEGA * (2 * int(bad) + max(0, diff - capacity))


def main():
    prefix = "cycle/bound_"
    p = read_ruling(prefix, use_clique=True)
    ensure(0 <= OMEGA <= p.eta, "excess multiplier")
    par = replace(p, use_patch=True, axes=read_axes(prefix), eta=p.eta - OMEGA)
    check_local(par, prefix, point_rule=correction)
    q = p.eta + 6 * p.tau
    ensure(q > 0 and 9 * p.alpha == 18 * q and 99 * p.beta == -1626 * q, "summation")
    ensure(2 * 2079 - 1626 == 2 * 1266 and 1266 % 3 == 0, "conversion")
    print(f"Q = {q}. Summation gives D > 18g - 1626. Hence n > 1266 and 3 | n give n >= 1269.")


if __name__ == "__main__":
    main()
