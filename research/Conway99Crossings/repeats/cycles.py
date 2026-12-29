"""Optional direct check of the two singleton counts in repeats.md."""

from itertools import product


# Low, ordinary high, distinguished high. Rows and columns are interchangeable.
COST = ((0, 2, 1), (2, 0, 0), (1, 0, 0))


def partitions(n, least=2):
    """Use half-lengths, so the parts sum to the number of pairs on one side."""
    if not n:
        yield ()
    for k in range(least, n+1):
        for rest in partitions(n-k, k):
            yield (k,) + rest


def score(labels):
    low = labels.count(0)
    single = low == 1 or len(labels) - low == 1
    extra = low == 1 and 2 not in labels
    return int(single) + int(extra)


def check(parts):
    # A right vertex j meets left vertices j and next[j] in its cycle.
    successor = []
    for k in parts:
        start = len(successor)
        successor.extend(start + (j+1) % k for j in range(k))
    labels = {x: score(x) for x in product(range(3), repeat=len(successor))}
    equality = 0
    for left, u in labels.items():
        prices = [tuple(COST[left[j]][a] + COST[left[i]][a] for a in range(3))
                  for j, i in enumerate(successor)]
        for right, v in labels.items():
            total = sum(row[a] for row, a in zip(prices, right))
            if total < u+v:
                raise ValueError((parts, left, right, total, u+v))
            equality += total == u+v
    return len(labels)**2, equality


if __name__ == "__main__":
    count = tight = 0
    for n in range(2, 7):
        for parts in partitions(n):
            cases, hits = check(parts)
            count += cases
            tight += hits
            print("Cycle lengths", tuple(2*k for k in parts), "assignments", cases, "tight", hits)
    if count != 2257794:
        raise ValueError("cycle census")
    print("Checked", count, "labelings, tight", tight)
