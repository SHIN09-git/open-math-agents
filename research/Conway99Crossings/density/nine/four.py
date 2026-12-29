"""Replay the two specified block tests on each of the four tables of graph 58.

Run python3 -B four.py from this directory. Only the Python standard library
and the local Python equations are used. No search logs or C++ program needed.
"""

from pathlib import Path

from replay import PAIRS, contradiction, decode, masks, prepare, survivors


GRAPH = "0204131525263436454656"
# First block and its domain size, surviving matrices, second block and its
# entire reduced domain. These are expectations, never inputs to a deletion.
PLAN = (
    ("02-16", 10, "1241 1421", "16-16", "6996 a5a5 cc33"),
    ("06-13", 10, "3480 3840", "06-06", "6996 a5a5 cc33"),
    ("36-45", 6, "2804", "26-45", "1082 2081 8012 8021"),
    ("26-45", 6, "8012", "36-45", "2408 2804 4802 8402"),
)


def read_tables(path):
    tables = []
    for line in path.read_text(encoding="ascii").splitlines():
        label, tag, weight, digits = line.split()
        if (label, tag, weight) != ("B", GRAPH, "1"):
            raise ValueError("wrong graph or weight")
        tables.append(decode(tag, 1, digits))
    if len(tables) != 4 or len({t[0] for t in tables}) != 4 or len({t[2] for t in tables}) != 1:
        raise ValueError("expected four distinct tables with a common first moment")
    return tables


def image(table):
    # (0 1)(2 3)(4 5) on labels. Reorder the four rows in each group.
    p = (1, 0, 3, 2, 5, 4, 6)
    perm = [PAIRS.index(tuple(sorted((p[i], p[j])))) for i, j in PAIRS]
    return tuple(tuple(sorted(tuple(row[j] for j in perm) for row in table[i])) for i in perm)


def block(name):
    return tuple(PAIRS.index(tuple(map(int, label))) for label in name.split("-"))


def show(options):
    # Four hexadecimal digits. Bit j of digit i records entry (i,j).
    return " ".join(sorted("".join(format(r, "x") for r in masks(a)) for a, _ in options))


def check(index, table, basis):
    first, count, kept, second, choices = PLAN[index]
    u, v = block(first), block(second)
    values, domains, groups = prepare(table, basis)
    if contradiction(values, domains, groups) or len(domains[u]) != count:
        raise ValueError("unexpected initial reduction")
    live = survivors(values, domains, groups, u)
    print(index+1, first, len(domains[u]), "->", show(live), flush=True)
    if not live or show(live) != kept:
        raise ValueError("first block disagrees")
    domains[u] = live
    if contradiction(values, domains, groups) or show(domains[v]) != choices:
        raise ValueError("unexpected second domain")
    if survivors(values, domains, groups, v):
        raise ValueError("second block has a survivor")
    print(index+1, second, show(domains[v]), "-> empty", flush=True)
    return count + len(domains[v])


def main():
    tables = read_tables(Path(__file__).with_name("four58.txt"))
    for i in (0, 2):
        if image(tables[i][0]) != tables[i+1][0]:
            raise ValueError("relabelled table differs")
    trials = [check(i, table, basis) for i, (table, basis, _) in enumerate(tables)]
    print("Tables", len(trials), "trials", sum(trials), "up to relabelling", sum(trials[::2]))


if __name__ == "__main__":
    main()
