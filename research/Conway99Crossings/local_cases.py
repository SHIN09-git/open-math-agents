"""Supplementary checks of matching.md §§2,4 and extremal.md §1.

Run with Python 3.10+ in this directory. These checks use the local
lemmas in the notes and do not read any of the numerical certificates.
"""

from itertools import combinations, permutations, product

from contraction import require


def possible(reverse):
    """Neither of the two matchings can break just one mate pair."""
    splits = [range(max(0, v - 1), min(v, 1) + 1) for v in reverse]
    return any(sum(left) != 1 and sum(reverse) - sum(left) != 1
               for left in product(*splits))


def triangle(degrees, inactive):
    # In §4, each label spends two units at O and zero on the
    # degree-four lines. Enumerate all six directed deficits on T,A,C.
    for values in product(range(3), repeat=6):
        t = dict(zip(permutations(range(3), 2), values))
        if any(t[i, j] + t[j, i] < 2 for i, j in combinations(range(3), 2)):
            continue
        gain = 0
        for i, (d, a) in enumerate(zip(degrees, inactive)):
            own = [t[i, j] for j in range(3) if j != i]
            rev = [t[j, i] for j in range(3) if j != i]
            if sum(own) != a - 2 or not possible(rev + [2] * (3 - d)):
                break
            if a == 4:
                # The charge vanishes. Apply the link counts of §1.
                if 2 in own:
                    gain += 4 * rev[own.index(2)]
                else:
                    links = 4 - sum(rev)
                    require(links <= 2, "mixed pairs")
                    gain += 2 if links == 2 and d < 2 else 4
        else:
            yield gain


def isolated(z, b, c):
    # Z->B,C then B->Z,C then C->Z,B. Do not assume x=k or y=g.
    for x, y, f, g, h, k in product(range(3), repeat=6):
        if (x + y, f + g, h + k) != (z - 2, b - 2, c - 2):
            continue
        if min(x + f, y + h, g + k) < 2:
            continue
        if possible((x, k)) and possible((y, g)):
            yield x, y


def gram():
    # X,Y,W,R,F,H in that order. Known entries use orthogonality and
    # the three norms in extremal.md. Every row must sum to zero.
    known = {(0, 1): 0, (0, 2): 0, (1, 2): 0, (0, 3): 0, (1, 4): 0,
             (0, 4): -2, (1, 3): -2, (2, 4): -2}
    unknown = [p for p in combinations(range(6), 2) if p not in known]
    for values in product(range(-4, 1), repeat=len(unknown)):
        entries = known | dict(zip(unknown, values))
        if all(sum(v for p, v in entries.items() if i in p) == -4 for i in range(6)):
            yield entries


def main():
    for abc, expected in [
        ((4, 4, 5), [(1, 1)]), ((4, 5, 5), [(1, 1)]), ((4, 4, 6), [(2, 0)]),
        ((4, 5, 6), []), ((5, 4, 4), []),
    ]:
        require(list(isolated(*abc)) == expected, ("isolated", abc))
    print("All five rows for two isolated labels agree")
    for d, a, bound in [
        ((2, 2, 2), (4, 4, 6), 8), ((1, 2, 3), (4, 4, 6), 8),
        ((2, 2, 2), (4, 5, 5), 4), ((1, 2, 3), (4, 4, 5), 4),
        ((1, 2, 3), (4, 5, 5), 4), ((1, 2, 3), (5, 4, 5), 4),
    ]:
        gains = list(triangle(d, a))
        require(gains and min(gains) >= bound, ("triangle", d, a))
        print(d, a, len(gains), "assignments, minimum guaranteed gain", min(gains))
    cycle = [0, 4, 2, 3, 1, 5]
    edges = {tuple(sorted((i, j))) for i, j in zip(cycle, cycle[1:] + cycle[:1])}
    expected = {p: -2 if p in edges else 0 for p in combinations(range(6), 2)}
    require(list(gram()) == [expected], "Gram matrix")
    print("Unique scaled Gram matrix, cycle X,F,W,R,Y,H")


if __name__ == "__main__":
    main()
