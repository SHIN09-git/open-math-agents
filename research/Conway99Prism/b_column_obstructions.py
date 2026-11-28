"""Prepare pairs of color-1 vertices whose individual quota solutions conflict."""
from b_asymmetric_projection import mask, quota
from b_projection_groups import KEPT, OMITTED, individual_columns
from itertools import combinations


def search_order(rows, z):
    permitted = {i for i in KEPT if quota(i, z)}
    forbidden = [r for r in rows if not set(r) <= permitted]
    remaining = set(rows) - set(forbidden)
    order = sorted(forbidden)
    while remaining:
        through = [{r for r in remaining if i in r} for i in sorted(permitted)]
        pivot = min((s for s in through if s), key=len)
        order.extend(sorted(pivot))
        remaining.difference_update(pivot)
    return [rows.index(r) for r in order]


def witness(rows):
    rows = tuple(sorted(rows))
    # Allow every color-1 vertex in every projected row. Only the mixed quotas
    # constrain each column in this certificate.
    columns = individual_columns(rows, {q: [OMITTED] for q in rows})
    for z, y in combinations(OMITTED, 2):
        if len(columns[z]) != 1 or len(columns[y]) != 1:
            continue
        common = (columns[z][0] & columns[y][0]).bit_count()
        if common != quota(z, y):
            return dict(rows=[mask(r) for r in rows], z=z, y=y,
                        orderZ=search_order(rows, z), orderY=search_order(rows, y))
    raise ValueError("no two individually forced columns give a different intersection")


def write_obstructions(path, projections):
    import json
    records = [witness(rows) for rows in sorted(set(projections))]
    path.write_text(json.dumps(records, separators=(",", ":")) + "\n", encoding="ascii")
    return len(records)
