"""Independently check two complete finite windows with exact rational arithmetic.

Run with Python 3: python check_examples.py
Output offsets are (d - B, s - E). No candidate power d**s is constructed.
"""
from fractions import Fraction


def log_enclosure(x, terms=16):
    """Bound log(x) for x >= 1 via 2*atanh((x-1)/(x+1))."""
    z = (x - 1) / (x + 1)
    partial = 2 * sum(z ** (2*i + 1) / (2*i + 1) for i in range(terms))
    tail = 2 * z ** (2*terms + 1) / ((2*terms + 1) * (1 - z*z))
    return partial, partial + tail


def scaled(k, interval):
    a, b = interval
    return (k*a, k*b) if k >= 0 else (k*b, k*a)


def window(t):
    w = 10**t
    base = 10**w
    exp = base // w
    log2 = log_enclosure(Fraction(2))
    log_five_fourths = log_enclosure(Fraction(5, 4))
    log10 = tuple(3*a+b for a, b in zip(log2, log_five_fourths))

    def width_class(d, s):
        # The tangent bounds for log(d/base) hold on both sides of base.
        lo = Fraction(s*(d-base), d)
        hi = Fraction(s*(d-base), base)
        lower = scaled(d-1-w*s, log10)
        upper = scaled(d-w*s, log10)
        if hi < lower[0]:
            return -1
        if lo >= upper[1]:
            return 1
        if lower[1] <= lo and hi < upper[0]:
            return 0
        raise ArithmeticError(f"uncertain length at offsets {d-base}, {s-exp}")

    hits = []
    for d in range(base-w, base+13*w+7):
        # Powers increase strictly in s, so these sentinels rule out every
        # exponent outside the range, including all smaller nonnegative ones.
        if width_class(d, exp-2) != -1 or width_class(d, exp+14) != 1:
            raise ArithmeticError("sentinel does not bound the exponents")
        for s in range(exp-1, exp+14):
            if width_class(d, s) == 0 and pow(d, s, 9) == s % 9:
                hits.append((d-base, s-exp))
    expected = [(-w, -1), (13*w+6, 13)]
    if hits != expected:
        raise ArithmeticError(f"unexpected candidates {hits}")
    print(f"t={t}, w={w}: {14*w+7} lengths checked, {14*w+5} excluded; "
          f"surviving (d-B,s-E) = {hits}")


if __name__ == "__main__":
    for t in (1, 2):
        window(t)
