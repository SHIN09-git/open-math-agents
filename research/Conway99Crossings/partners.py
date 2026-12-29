"""Small arithmetic checks for partners.md.  Run with Python 3, no dependencies."""


def check():
    n, valency, lam, mu = 99, 14, 1, 2
    line = 3
    branch = valency - (line - 1)
    inside = line * branch
    outside = n - inside - line
    # (A - 2I)^2 = (valency - mu + 4)I + (lam - mu - 4)A + mu J.
    common = [mu * line**2 + (lam - mu - 4) * k for k in range(4)]
    if common != [18, 13, 8, 3]:
        raise ValueError(common)

    # For four common partners, build the weighted support edge by edge.
    weights = [2, 2, 1, 1, 1, 1]
    total = line * sum(weights)
    l2 = line * sum(w * w for w in weights)
    adj = (line - 1) * l2
    adj += sum(2 * line * w * u for w in weights[:2] for u in weights[2:])
    quadratic9 = 9 * (3 * l2 - adj) + total**2
    # At each vertex 3v is 2 mod 3, so (3v+1)(3v-2) is nonnegative.
    if total % 9 != 6 or quadratic9 != 36:
        raise ValueError((total, quadratic9))
    budget9 = 7 * quadratic9 - 2 * n
    extra = common[0] - line * (len(weights) - 2)
    bound3 = total // 3 - 3 * sum(weights[:2])
    required9 = extra * (bound3 + 1) * (bound3 - 2)
    if not (bound3 <= -4 and required9 > budget9):
        raise ValueError((budget9, required9))
    possible = [m for m in range(4) if line * m + branch - m >= common[0]]
    if possible != [3]:
        raise ValueError(possible)

    remaining = valency // 2 - line * mu
    count = outside // line
    minimum = branch - 1 - common[3]
    limit = common[0] - line
    if remaining != 1 or outside % line or minimum <= 0:
        raise ValueError((remaining, outside, minimum))
    if 2 * minimum <= limit or count // minimum != 2:
        raise ValueError((minimum, limit, count))

    # On five vertices check that each edge belongs to at most one
    # triangle only up to six edges.  Complements of the actual edge
    # relations of five putative transverse partners have this property.
    pairs = [(i, j) for i in range(5) for j in range(i)]
    largest = 0
    for mask in range(1 << len(pairs)):
        graph = [set() for _ in range(5)]
        arcs = [(i, j) for k, (i, j) in enumerate(pairs) if mask >> k & 1]
        for i, j in arcs:
            graph[i].add(j)
            graph[j].add(i)
        if all(len(graph[i] & graph[j]) <= 1 for i, j in arcs):
            largest = max(largest, len(arcs))
    have = count + branch - 5
    need = 5 * minimum - 2 * largest
    if count - 1 - (inside - common[0]) != 1 or largest != 6 or have >= need:
        raise ValueError((largest, have, need))

    h = n // line
    external = n * valency // 2 - h * line * (line - 1) // 2
    forced = external - h * (h - 1) // 2
    if n % line or forced != 2 * h:
        raise ValueError((h, external, forced))
    print("common neighbours by k:", common)
    print("four partners: required", required9 // 9, "budget", budget9 // 9)
    print("anticomplete transverse pair: common partners", possible[0])
    print("outer lines", count, "minimum per transverse partner", minimum)
    print("anticomplete partners: required", 2 * minimum, "available", limit)
    print("five partners: required", need, "available", have)
    print("partition: cross edges", external, "partnerships", forced // 2)


if __name__ == "__main__":
    check()
