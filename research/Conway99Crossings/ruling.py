"""Verify n > 1061 + 2g and n >= 1248. See ruling.md and colour.md."""

from excess import LABELS, Parameters, check_local
from verify import BASE, ensure


def read_ruling(prefix="ruling/bound_"):
    path = BASE / f"{prefix}coefficients.txt"
    rows = [tuple(map(int, line.split())) for line in path.read_text(encoding="ascii").splitlines()]
    ensure(list(map(len, rows)) == [6, 4, 7] + [7] * 7, "table dimensions", path)
    alpha, beta, b, eta, tau, mu = rows[0]
    ensure(mu > 0, "ruling multiplier")
    bonus = (0,) + rows[1]
    u = dict(zip(LABELS, rows[2]))
    f = {(s, t): rows[2 + s][t - 1] for s in LABELS for t in LABELS}
    return Parameters(alpha, beta, b, eta, tau, bonus, u, f, mu=mu)


def main():
    par = read_ruling()
    check_local(par, "ruling/bound_")
    q = par.eta + 6 * par.tau
    ensure(q > 0 and 9 * par.alpha == 22 * q and 99 * par.beta == -2036 * q, "summation")
    print(f"Q = {q}. Summation gives D > 22g - 2036, hence n > 1061 + 2g.")
    ensure(2079 - 9 * 92 == 1251 and 1061 + 2 * 93 == 1247, "case split")
    ensure(1061 + 2 * 94 > 1248 and 1248 % 3 == 0, "equality")
    print("n >= 1248. Equality requires g = 93 and D = 12.")


if __name__ == "__main__":
    main()
