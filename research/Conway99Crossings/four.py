"""Integer count using the four-line obstruction. Verify clique/ separately."""

from functools import cache
from itertools import combinations

from deficits import verify_shapes, with_deficits
from moments import verify_products
from resolution import verify_resolutions
from separation import check
from verify import ensure
from zero import representatives

FOURS = tuple(combinations(range(7), 4))


@cache
def has_four(nonedges):
    return any(all((i, j) not in nonedges for i, j in combinations(group, 2))
               for group in FOURS)


def four_rule(rules):
    local = with_deficits(rules)

    def rule(par, deg, ng, a):
        # Keep even the discarded graphs' cell types for the grid test.
        # The branch-and-bound calls us only at leaves still needing a test.
        # Degrees are sorted. Four vertices of a clique have degree >= 3.
        if deg[3] >= 3:
            nonedges = frozenset((i, j) for i in range(7) for j in ng[i] if i < j)
            if has_four(nonedges):
                return None
        return local(par, deg, ng, a)

    return rule


if __name__ == "__main__":
    verify_resolutions()
    verify_products()
    pattern = "four/bound_"
    all_pairs = frozenset(combinations(range(7), 2))
    omitted = sum(has_four(all_pairs - edges) for deg, edges in representatives()
                  if deg != (0, 0, 4, 4, 4, 4, 4))
    ensure(omitted == 100, "four-line graph count")
    print(f"{omitted} representatives excluded by the four-line theorem")
    check(pattern, four_rule(verify_shapes(pattern)), 1284)
