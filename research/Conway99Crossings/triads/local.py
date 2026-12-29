"""Direct checks of the cycle, line-pair and grid inequalities in triads.md."""

from itertools import combinations_with_replacement, product


def require(ok, *data):
    if not ok:
        raise ValueError(data)


def partitions(n, minimum=2):
    """Cycle half-lengths in nondecreasing order."""
    if n == 0:
        yield ()
    for k in range(minimum, n+1):
        for rest in partitions(n-k, k):
            yield (k,) + rest


def cycles():
    # Labels at one threshold: low, ordinary high, distinguished high.
    count = 0
    for h in (0, 1):
        cost = ((0, 7+h, 4), (7+h, 0, 0), (4, 0, 0))
        for n in range(2, 7):
            scores = {}
            for labels in product(range(3), repeat=n):
                z = labels.count(0)
                scores[labels] = (4 * (z == 1 or n-z == 1)
                                  + (3+h) * (z == 1 and 2 not in labels))
            for parts in partitions(n):
                # In each cycle, a right vertex joins two successive left vertices.
                nxt = []
                for k in parts:
                    start = len(nxt)
                    nxt.extend(start+(i+1) % k for i in range(k))
                for left, a in scores.items():
                    values = [tuple(cost[left[j]][c]+cost[left[i]][c] for c in range(3))
                              for j, i in enumerate(nxt)]
                    for right, b in scores.items():
                        total = sum(row[c] for row, c in zip(values, right))
                        require(a+b <= total, h, parts, left, right)
                        count += 1
    require(count == 2*2257794, count)
    print("Threshold and cycle labelings", count)


def lines():
    # Use the largest possible number of charged sides at each multiplicity.
    count = 0
    for (r, x), (s, y) in combinations_with_replacement([(0, 0), (1, 0), (2, 0), (2, 1)], 2):
        for c in range(r+1):
            charged = int(r > 0 and not x) + int(s > 0 and not y) if not c else 0
            price = sum(4 if y else 7+h for h in range(r, s))
            require(price+charged <= (8-4*x)*(r-c)+(8-4*y)*(s-c), r, s, x, y, c)
            count += 1
    print("Unordered line types and multiplicities", count)


def grids():
    # Only the presence of a crossing matters. Allow all nine bits independently.
    count = 0
    for row in product((0, 1), repeat=3):
        for col in product((0, 1), repeat=3):
            for cross in product((0, 1), repeat=9):
                value = 0
                for i, j in product(range(3), repeat=2):
                    if cross[3*i+j]:
                        if sum(row) > row[i] and sum(col) > col[j]:
                            break
                        value += 4*row[i]*col[j]
                    else:
                        value -= 1 + max(row[i], col[j])
                else:
                    require(value <= 0, row, col, cross, value)
                    count += 1
    print("Permitted transversal and crossing patterns", count)


if __name__ == "__main__":
    lines()
    grids()
    cycles()
