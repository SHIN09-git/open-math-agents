"""If no line lies on six grids, n >= 1290. See redfree.md for the hypotheses."""

from collections import Counter
from itertools import combinations

from deficits import verify_shapes, with_deficits
from four import has_four
from moments import verify_products
from resolution import verify_resolutions
from separation import check
from verify import ensure
from zero import representatives


def red_free_rule(rules):
    local = with_deficits(rules)

    def rule(par, deg, ng, a):
        # All 350 cell types are kept for the grid check. These restrictions
        # enter only the separate point test, at leaves still needing a bound.
        if 6 in deg or sum(deg) >= 24:
            return None
        if deg[3] >= 3:
            missing = frozenset((i, j) for i in range(7) for j in ng[i] if i < j)
            if has_four(missing):
                return None
        return local(par, deg, ng, a)

    return rule


def census():
    pairs = frozenset(combinations(range(7), 2))
    counts = Counter()
    for deg, edges in representatives():
        if deg == (0, 0, 4, 4, 4, 4, 4):
            continue
        if has_four(pairs - edges):
            counts["clique"] += 1
        elif 6 in deg:
            counts["red"] += 1
        elif len(edges) >= 12:
            counts["dense"] += 1
        else:
            counts["kept"] += 1
    ensure(counts == {"clique": 100, "red": 33, "dense": 33, "kept": 421},
           "red-free census")
    print("Point graph census:", dict(counts))


if __name__ == "__main__":
    print("Assume no line on six grids. Check clique/ and density/ separately.")
    verify_resolutions()
    verify_products()
    census()
    pattern = "redfree/bound_"
    check(pattern, red_free_rule(verify_shapes(pattern)), 1290)
    print("If there is no red line, n >= 1290.")
