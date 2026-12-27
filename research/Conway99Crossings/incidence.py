"""Verify n >= 1245 by the red-line identity in incidence.md. Python >= 3.10."""

from math import comb

from excess import LABELS, Parameters, check_local
from verify import BASE, ensure


def certificate(reference):
    prefix = f"incidence/{reference}_"
    path = BASE / f"{prefix}coefficients.txt"
    rows = [tuple(map(int, line.split())) for line in path.read_text(encoding="ascii").splitlines()]
    ensure(list(map(len, rows)) == [7, 4, 7] + [7] * 7, "table dimensions", path)
    target, alpha, beta, b, eta, tau, gamma = rows[0]
    ensure(target == reference, "wrong reference", target)
    bonus = (0,) + rows[1]
    u = dict(zip(LABELS, rows[2]))
    f = {(s, t): rows[2 + s][t - 1] for s in LABELS for t in LABELS}
    par = Parameters(alpha, beta, b, eta, tau, bonus, u, f, target, gamma)
    print(f"Reference grid count {reference}")
    check_local(par, prefix)
    return par


def red_upper_bound(n, g):
    """Use M <= n and 2m_p >= 30(s_p - 1) + 2(e_p - 6)."""
    for s in range(1, 8):
        e = 6 * s - comb(s, 2)
        m = comb(e, 2) - 15 * s - (7 - s) * comb(s, 2)
        ensure(2 * m >= 30 * (s - 1) + 2 * (e - 6), "red star", s)
    return (2 * n + 42 * 99 - 18 * g) // 90


def main():
    p, q = certificate(93), certificate(94)
    limit = 1242
    # For n <= limit, nonnegative D gives g >= 93, with D = 0 at g = 93.
    ensure(2079 - limit == 9 * p.reference, "small grid counts")
    gap = 9 * p.reference * p.alpha + 99 * p.beta
    ensure(gap > 0, "g=93")
    print(f"g = 93, D = 0, gap {gap}")

    # For g >= 94 and n <= limit, the most permissive red bound is at g = 94.
    red = red_upper_bound(limit, q.reference)
    ensure(red == 55, "red line bound")
    scale = q.eta + 6 * q.tau
    upper_d = 2 * (limit - 2079 + 9 * q.reference)
    gap = 9 * q.reference * q.alpha + 99 * q.beta - scale * upper_d
    slope = 9 * q.alpha - 3 * red * q.gamma - 18 * scale
    ensure(gap > 0 and slope >= 0, "g >= 94")
    print(f"g >= 94, R <= {red}, gap >= {gap} + {slope} * (g - 94)")
    ensure(limit % 3 == 0, "divisibility")
    print("Since 3 divides n, n >= 1245.")


if __name__ == "__main__":
    main()
