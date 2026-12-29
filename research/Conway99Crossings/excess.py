"""Integer verification of n > g + 1146. See excess.md for the graph reductions."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement, product
from math import comb

from verify import ensure, read_tables
from zero import representatives

# The index is the label. Label 5 has degree 1, label 7 has degree 2.
LABELS = tuple(range(1, 8))
DEG = (0, 1, 2, 3, 4, 1, 6, 2)
LOW = (0, 2, 0, 0, 0, 0, 0, 5)
CAP = (12, 10, 4, 6, 4, 0, 0, 8)
ALPHA = 1100000
BETA = -9330000
B = 41146
ETA = 157494
TAU = 56251
BONUS = (0, 0, 0, 58919, 104021)
U = {1: 0, 2: 0, 3: 22807, 4: 22807, 5: 0, 6: 0, 7: 0}
ROWS = (
    (-20861, -3532, 2303, 22986, 0, 7064, -20861),
    (-18850, 473, 18378, 22448, 0, 28118, -236),
    (0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0),
    (-48882, 0, 2844, 8748, -165000, 0, -7433),
)
F = {(i, j): ROWS[i - 1][j - 1] for i in LABELS for j in LABELS}


def charge(r, a):
    """Lower bound on E_T in terms of the active vertices outside grids."""
    active = 2 * r - a
    if active in (1, 3):
        return 3
    if active == 2:
        return 2
    return active % 2


@dataclass(frozen=True)
class Parameters:
    alpha: int
    beta: int
    b: int
    eta: int
    tau: int
    bonus: tuple
    u: dict
    f: dict
    # The incidence certificates use a reference grid count. The ruling
    # certificate instead uses the colouring lemma and its multiplier mu.
    reference: int | None = None
    gamma: int = 0
    mu: int = 0
    use_clique: bool = False
    use_patch: bool = False
    axes: dict | None = None
    transfer: int = 0
    odd_weight: int = 0
    limit_marks: bool = False

    @property
    def refined(self):
        return self.reference is not None or self.mu > 0


def extra(par, deg, ng, values):
    # On a nonedge, an opposite inactive count below four requires at least
    # one unit of deficit here. An opposite zero requires two.
    e = sum(deg) // 2
    for i in range(7):
        need = sum((values[j] < 4) + (values[j] == 0) for j in ng[i])
        if par.use_patch and e >= 9 + deg[i]:
            # If fewer than two other nonedges avoid i,j then neither
            # directed deficit on ij can equal one.
            restricted = [j for j in ng[i] if 9 + deg[i] + deg[j] <= e]
            if len(restricted) == len(ng[i]) and values[i] % 2:
                return None
            need += sum(0 < values[j] < 4 for j in restricted)
        if values[i] < need:
            return None

    small = [i for i in range(7) if values[i] == 2 and deg[i] < 4]
    if not small:
        return 0

    # Vertices with positive charge remain available throughout the deletion test.
    exempt = {i for i in range(7) if charge(6 - deg[i], values[i])}
    available = exempt | {
        i for i in range(7) if 0 < values[i] < 12 - 2 * deg[i]
        and (values[i] != 4 or deg[i] <= 1)
    }
    if par.refined:
        # Two candidates force both nonedges to be mixed. If a zero-charge
        # partner is used, its m <= h - 2 since z >= 1.
        required = [0] * 7
        for i in small:
            candidates = available & ng[i]
            if len(candidates) == 2:
                for j in candidates:
                    required[j] += 1
        for j, count in enumerate(required):
            if count and j not in exempt and count + 2 > 12 - 2 * deg[j] - values[j]:
                return 2 * par.tau

    while True:
        keep = exempt | {
            i for i in available
            if len(available & ng[i]) >= (4 if values[i] == 4 else 2)
        }
        if any(i not in keep for i in small):
            return 2 * par.tau
        if keep == available:
            break
        available = keep

    # Use at most one triple at this point. Do not add a deletion charge here.
    gain = 0
    for i, j, k in combinations(small, 3):
        if i in ng[j] and j in ng[k] and k in ng[i]:
            positive = [deg[t] for t in (i, j, k) if deg[t]]
            if positive:
                gain = max(gain, par.bonus[4 if len(positive) > 1 else positive[0]])
    return gain


def trials(par, deg, edges, weights, keys):
    """Try every label vector. Record the cell types before testing any scores."""
    if deg == (0, 0, 4, 4, 4, 4, 4):
        return  # Excluded by the incidence identity in excess.md.
    e = len(edges)
    r = min(2, deg.count(6))
    m = comb(e, 2) - sum(comb(d, 2) for d in deg)
    ng = [{j for j in range(7) if i != j and (min(i, j), max(i, j)) not in edges}
          for i in range(7)]
    ngmask = [sum(1 << j for j in others) for others in ng]
    # need[S] is twice the number of internal nonedges of S.
    need = [0] * 128
    for s in range(1, 128):
        i = (s & -s).bit_length() - 1
        need[s] = need[s & (s - 1)] + 2 * (s & ngmask[i]).bit_count()

    choices = [(1, 5) if d == 1 else (2, 7) if d == 2 else (d,) for d in deg]
    for labels in product(*choices):
        upper = [0] * 128
        for s in range(1, 128):
            i = (s & -s).bit_length() - 1
            upper[s] = upper[s & (s - 1)] + CAP[labels[i]]
            if upper[s] < need[s]:
                break
        else:
            coeff = [par.eta - 2 * par.b * (d > 0) - min(2, d) * par.u.get(t, 0)
                     for d, t in zip(deg, labels)]
            fixed = 4 * par.b * m - par.alpha * e - par.beta - par.eta * need[-1]
            fixed -= 3 * par.mu * deg.count(6)
            if par.reference is not None:
                fixed -= par.gamma * deg.count(6) * (par.reference + e)
            for i, j in edges:
                s, t = labels[i], labels[j]
                pair = tuple(sorted((s, t)))
                k = e + 1 - deg[i] - deg[j]
                keys[pair].add((k, r))
                fixed += weights[pair + (k, r)]
                coeff[i] -= par.f[s, t]
                coeff[j] -= par.f[t, s]
            yield labels, ng, need, fixed, coeff


def point_bound(par, deg, labels, ng, need, fixed, coeff, *, point_rule=extra,
                point_addition=None):
    """Return a lower bound on the point margin by an integer branch and bound."""
    cap = [CAP[t] for t in labels]
    choices = []
    for i, t in enumerate(labels):
        low = max(LOW[t], sum(2 for j in ng[i] if cap[j] == 0))
        choices.append([(a, coeff[i] * a + par.tau * charge(6 - deg[i], a)
                            - par.transfer * (deg[i] == 0 and a == 0)
                            - 2 * par.odd_weight * (deg[i] == 0 and a == 3))
                        for a in range(low, cap[i] + 1) if a != 1])
    order = sorted(range(7), key=lambda i: (-coeff[i], len(choices[i])))
    target = need[-1]

    # Lower bound for the remaining cost, keeping only a minimum total.
    # Any finite number is a lower bound for an empty set of completions.
    empty = 10**15
    lower = [[empty] * (target + 1) for _ in range(8)]
    lower[7][0] = 0
    for k in reversed(range(7)):
        i = order[k]
        for s in range(target + 1):
            lower[k][s] = min((c + lower[k + 1][max(0, s - v)] for v, c in choices[i]),
                              default=empty)
    if fixed + lower[0][target] > 0:
        return fixed + lower[0][target]

    # A partial subset S must still reach need[V] for every superset V,
    # even if the additional vertices are all assigned their upper bounds.
    demand = need.copy()
    for i in range(7):
        for s in range(128):
            if not s & (1 << i):
                demand[s] = max(demand[s], demand[s | (1 << i)] - cap[i])
    subsets = [[0]]
    for i in order:
        subsets.append(subsets[-1] + [s | (1 << i) for s in subsets[-1]])
    sums = [0] * 128
    values = [0] * 7

    def visit(k, total, remaining):
        margin = total + lower[k][max(0, remaining)]
        if margin > 0:
            return margin
        if k == 7:
            cost = point_rule(par, deg, ng, values)
            if cost is None:
                return empty
            if par.refined:
                # The base cost already includes tau * sum(C). Here -remaining
                # equals the local excess D_p^*.
                fees = [charge(6 - d, a) for d, a in zip(deg, values)]
                cost = max(cost, par.tau * (-2 * remaining - sum(fees)))
                if par.use_clique and remaining < 0:
                    # Positive excess is carried by a nonedge. If the
                    # positive-charge vertices form a clique, the other
                    # endpoint must have E >= 2 and C = 0.
                    paid = {j for j, fee in enumerate(fees) if fee}
                    if all(not (ng[j] & paid) for j in paid):
                        cost = max(cost, 2 * par.tau)
            # The pessimistic -2 per marked line was included before pruning.
            # In cuts.md at most -remaining marks can incur this penalty.
            if par.odd_weight and (remaining == 0 or par.limit_marks):
                marks = sum(d == 0 and a == 3 for d, a in zip(deg, values))
                total += 3 * par.odd_weight * max(0, marks + remaining)
            # A nonnegative term funded separately from the maximum above.
            if point_addition is not None:
                total += point_addition(deg, ng, values)
            return total + cost
        i = order[k]
        bit = 1 << i
        local = empty
        for v, c in choices[i]:
            for s in subsets[k]:
                sums[s | bit] = sums[s] + v
                if sums[s | bit] < demand[s | bit]:
                    break
            else:
                values[i] = v
                local = min(local, visit(k + 1, total + c, remaining - v))
        return local

    return visit(0, fixed, target)


def grid_bound(par, grid, weights, prices, keys):
    """Use separate minima over the possible types and directions in each cell."""
    surplus = 0
    axes = par.axes.get(grid, {}) if par.axes else {}
    for side in (0, 1):
        lines = grid[side]
        if par.mu and sum(CAP[t] == 0 for t in lines) >= 2:
            # Two zero counts force all three to be zero. Each red line
            # in such a ruling can be charged in at most one grid.
            if any(LOW[t] for t in lines):
                return None
            surplus += 9 * par.mu * lines.count(6)
            continue
        for d in lines:
            h = sum(prices.get((side, d, t), 0) - par.f[d, t] for t in grid[1 - side])
            if axes:
                h += sum(axes.get(("r", side, t), 0) + 2 * axes.get(("x", side, t), 0)
                         for t in lines) - 3 * axes.get(("x", side, d), 0)
            surplus -= max(CAP[d] * h, LOW[d] * h)
    for i, j in product(*grid):
        a, b = sorted((i, j))
        off = sum(side.count(6) for side in grid) - (i == 6) - (j == 6)
        scores = []
        for k, r in keys[a, b]:
            bonus = 1 if r != 1 else 2 * (6 in (i, j))
            for side, through, tip in ((0, i, j), (1, j, i)):
                hit = list(grid[side])
                hit.remove(through)
                if k and any(CAP[s] == 0 for s in hit):
                    continue
                cost = sum(par.u[d] + (DEG[d] == 1) * par.b * bonus + prices.get((side, d, tip), 0)
                           for d in hit)
                if axes:
                    cost += sum(axes.get(("r", side, d), 0) for d in hit)
                    cost += 2 * axes.get(("x", side, through), 0)
                e = k + DEG[i] + DEG[j] - 1
                scores.append(k * cost - weights[a, b, k, r] + par.gamma * e * off)
        if not scores:
            return None
        surplus += min(scores)
    return surplus


def check_local(par, prefix, *, point_rule=extra, point_addition=None):
    """Check every point and grid inequality for this set of multipliers."""
    weights, prices = read_tables(prefix)
    ensure(min(par.b, par.eta, par.tau, par.gamma, par.mu, par.odd_weight,
               *par.u.values(), *par.bonus) >= 0,
           "negative multiplier")
    ensure(par.reference is not None or par.gamma == 0, "missing reference")
    ensure(max(par.bonus) <= 2 * par.tau and par.bonus[4] <= 4 * par.b, "triple charge")
    for d in (1, 2, 3):
        ensure(par.bonus[d] <= 2 * par.b + min(2, d) * par.u[d], "single positive line", d)

    keys = defaultdict(set)
    count = 0
    bounds = []
    for deg, edges in representatives():
        if deg != (0, 0, 4, 4, 4, 4, 4):
            count += 1
        for test in trials(par, deg, edges, weights, keys):
            value = point_bound(par, deg, *test, point_rule=point_rule,
                                point_addition=point_addition)
            ensure(value > 0, "point test", deg, edges, test[0], value)
            bounds.append(value)
    ensure(sum(map(len, keys.values())) == len(weights), "unused cell weight")
    print(f"{count} point graphs, {len(bounds):,} label assignments, {len(weights)} cell types")
    print(f"Every point margin is at least {min(bounds)}")
    grids = list(combinations_with_replacement(combinations_with_replacement(LABELS, 3), 2))
    ensure(set(prices) | set(par.axes or {}) <= set(grids), "unknown grid")
    slacks = [grid_bound(par, g, weights, prices[g], keys) for g in grids]
    possible = [s for s in slacks if s is not None]
    ensure(min(possible) > 0, "grid test", min(possible))
    print(f"{len(grids):,} grid templates, {len(possible):,} pass the cell test")
    print(f"Minimum grid margin = {min(possible)}")


def main():
    check_local(Parameters(ALPHA, BETA, B, ETA, TAU, BONUS, U, F), "excess_")
    q = ETA + 6 * TAU
    ensure(q > 0 and 9 * ALPHA == 20 * q and 99 * BETA == -1866 * q, "summation")
    print(f"Q = {q}. Summation gives D > 20g - 1866, hence n > g + 1146.")
    ensure(2079 - 9 * 93 == 1242 and 1146 + 94 == 1240 and 1242 % 3 == 0, "case split")
    print("D >= 0 and 3 | n complete the proof of n >= 1242.")


if __name__ == "__main__":
    main()
