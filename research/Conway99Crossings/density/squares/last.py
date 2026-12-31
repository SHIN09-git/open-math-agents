"""Check the last 51-vertex graph using only sets and small integers.

A TEST line has an ordered list of pairs, then the matching permutations
from square i to square j, in increasing i then increasing j < i. Only
disjoint pairs of labels need a permutation.
"""
import sys
from itertools import combinations, product
from pathlib import Path


def check(ok):
    if not ok:
        raise ValueError("invalid partial graph or transcript")


def build(line):
    tag, code, *perms = line.split()
    check(tag == "TEST" and len(code) == 18)
    edges = [(int(a), int(b)) for a, b in zip(code[::2], code[1::2])]
    check(len(set(edges)) == 9 and set(edges) <= set(combinations(range(7), 2)))
    # Here 0 denotes p, the endpoints are 1..14, and squares start at 15.
    nbr = [set() for _ in range(51)]

    def link(u, v):
        check(u != v and v not in nbr[u])
        nbr[u].add(v)
        nbr[v].add(u)

    def endpoints(e, x):
        return (1 + 2*e[0] + x % 2, 1 + 2*e[1] + x // 2)

    for k in range(1, 15):
        link(0, k)
        if k % 2:
            link(k, k+1)
    boxes = [tuple(range(i, i+4)) for i in range(15, 51, 4)]
    for i, e in enumerate(edges):
        for x, u in enumerate(boxes[i]):
            for k in endpoints(e, x):
                link(k, u)
            for y in (x ^ 1, x ^ 2):
                if y > x:
                    link(u, boxes[i][y])
        for j, f in enumerate(edges[:i]):
            if set(e).isdisjoint(f):
                perm = list(map(int, perms.pop(0)))
                check(sorted(perm) == [0, 1, 2, 3])
                for x in range(4):
                    link(boxes[i][x], boxes[j][perm[x]])
    check(not perms)
    need = {(u, v): 2 - int(v in nbr[u]) - len(nbr[u] & nbr[v])
            for u, v in combinations(range(51), 2)}
    check(min(need.values()) >= 0)
    domains = {}
    for e in combinations(range(7), 2):
        if e in edges:
            continue
        available = [boxes[j] for j, f in enumerate(edges) if set(e).isdisjoint(f)]
        for x in range(4):
            options = []
            for selected in product(*available):
                row = set(endpoints(e, x)) | set(selected)
                pairs = frozenset(combinations(sorted(row), 2))
                if all(need[a] for a in pairs) and all(
                        len(r & row) + (v in row) <= 2 for v, r in enumerate(nbr)):
                    options.append(pairs)
            domains[(e, x)] = options
    check(len(domains) == 48)
    return domains, {k: n for k, n in need.items() if n}


def reduce(domains, need):
    # Work on one pair of old vertices at a time, restarting after a change.
    while True:
        if not all(domains.values()):
            return False
        for p, target in need.items():
            maybe = [x for x, opts in domains.items() if any(p in r for r in opts)]
            forced = [x for x in maybe if all(p in r for r in domains[x])]
            if not len(forced) <= target <= len(maybe):
                return False
            if len(forced) == len(maybe):
                continue
            if target in (len(forced), len(maybe)):
                keep = target == len(maybe)
                for x in set(maybe) - set(forced):
                    domains[x] = [r for r in domains[x] if (p in r) == keep]
                break
        else:
            return True


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("last.txt")
    line, = path.read_text(encoding="ascii").splitlines()
    domains, need = build(line)
    check(reduce(domains, need))
    print("After reduction:", sum(map(len, domains.values())), "choices on 48 corners")
    for x in sorted(domains, key=lambda a: len(domains[a])):
        if len(domains[x]) > 1 and all(
                not reduce({**domains, x: [r]}, need) for r in domains[x]):
            print("Group", x[0], "corner", x[1], "excluded all", len(domains[x]), "choices")
            return
    raise ValueError("an exclusion was not established")


if __name__ == "__main__":
    main()
