"""Integer cross-check of the two corner-product contradictions in moments.md."""

from itertools import combinations, combinations_with_replacement, product

from verify import ensure


def first(x, s, w, r, y):
    # In cyclic order the six vectors are X,S,W,R,Y,C, with sum zero.
    return dict(OT=x, OQ=s, OA=w, OP=r, OU=y, OB=-x-s-w-r-y,
                TU=-x, UA=-y, TA=-w, TP=-r, UQ=-s, TB=w+r, UB=x+s, AB=y)


def second(x, f, w, r, y):
    # In cyclic order the vectors are X,F,W,R,Y,H.
    return dict(OT=x, OC=f, OA=w, OP=r, OU=y, OD=-x-f-w-r-y,
                TA=-x, UA=-w, TU=-y, TP=-r, AC=x, UC=-x-f, TD=y+r, UD=w+x+f)


def gram(a, b):
    # Scaled by 1/7. Use the first five entries of the cyclic order as a basis.
    return sum(x * y * (4 if i == j else -2 if abs(i-j) == 1 else 0)
               for i, x in enumerate(a) for j, y in enumerate(b))


def lower_bound(options, target, left, right):
    """Minimize the product sum for four corners with the given vector sum."""
    # Meet in pairs. A row is the value of the five basis vectors at a corner.
    best = {}
    for (x, px), (y, py) in combinations_with_replacement(options, 2):
        key = tuple(a + b for a, b in zip(x, y))
        cost = px[left] * px[right] + py[left] * py[right]
        if key not in best or cost < best[key]:
            best[key] = cost
    totals = []
    for key, cost in best.items():
        rem = tuple(t - v for t, v in zip(target, key))
        if rem in best:
            totals.append(cost + best[rem])
    ensure(totals, "corner group has no candidates")
    return min(totals)


def check(labels, make, left, right):
    basis = [tuple(int(i == j) for j in range(5)) for i in range(5)]
    # The coefficient vector of each nongrid patch in the chosen basis.
    cols = [make(*unit) for unit in basis]
    forms = {k: tuple(col[k] for col in cols) for k in cols[0]}
    pairs = ["".join(pair) for pair in combinations(labels, 2)]
    ensure(forms.keys() <= set(pairs), "label order")
    for a in forms.values():
        ensure(gram(a, a) == 4, "oriented norm")
    for i in labels:
        for col in cols:
            ensure(sum(v for k, v in col.items() if i in k) == 0, "label sum")

    # Outside its patch a vector sees at most four other corners and, for
    # a shared label, one endpoint. Use the conservative interval [-4,1].
    rows = []
    for row in product(range(-4, 2), repeat=5):
        values = make(*row)
        if max(values.values()) <= 1 and min(values.values()) >= -4:
            rows.append((row, values))

    total = 0
    for k in pairs:
        form = forms.get(k, (0,) * 5)
        target = tuple(gram(form, unit) for unit in basis)
        incident = [j for j in forms if j != k and not set(j).isdisjoint(k)]
        # On a shared label the entries are nonpositive. A zero group
        # sum therefore forces every individual entry to vanish.
        zeros = [j for j in incident if gram(form, forms[j]) == 0]
        options = [(row, v) for row, v in rows
                   if (k not in forms or v[k] == 1)
                   and all(v[j] <= 0 for j in incident)
                   and all(v[j] == 0 for j in zeros)]
        total += lower_bound(options, target, left, right)
    required = 7 * gram(forms[left], forms[right])
    ensure((total, required) == (-12, -14), "product obstruction")
    print(f"{left} x {right}: sum >= {total} over 21 groups, required {required}")


def verify_products():
    check("OTUABPQ", first, "OU", "OP")
    check("OTUACDP", second, "OT", "OD")


if __name__ == "__main__":
    verify_products()
