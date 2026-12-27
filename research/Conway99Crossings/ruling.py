"""Verify the two ruling inequalities and n >= 1251. See ruling.md and colour.md."""

from excess import LABELS, Parameters, check_local
from verify import BASE, ensure


def read_ruling(prefix, use_clique=False):
    path = BASE / f"{prefix}coefficients.txt"
    rows = [tuple(map(int, line.split())) for line in path.read_text(encoding="ascii").splitlines()]
    ensure(list(map(len, rows)) == [6, 4, 7] + [7] * 7, "table dimensions", path)
    alpha, beta, b, eta, tau, mu = rows[0]
    ensure(mu > 0, "ruling multiplier")
    bonus = (0,) + rows[1]
    u = dict(zip(LABELS, rows[2]))
    f = {(s, t): rows[2 + s][t - 1] for s in LABELS for t in LABELS}
    return Parameters(alpha, beta, b, eta, tau, bonus, u, f, mu=mu, use_clique=use_clique)


def main():
    par = read_ruling("ruling/bound_")
    check_local(par, "ruling/bound_")
    q = par.eta + 6 * par.tau
    ensure(q > 0 and 9 * par.alpha == 22 * q and 99 * par.beta == -2036 * q, "summation")
    print(f"Q = {q}. Summation gives D > 22g - 2036, hence n > 1061 + 2g.")
    ensure(2079 - 9 * 92 == 1251 and 1061 + 2 * 93 == 1247, "case split")
    ensure(1061 + 2 * 94 > 1248 and 1248 % 3 == 0, "equality")
    print("The first bound gives n >= 1248. Equality would require g = 93 and D = 12.")

    par = read_ruling("ruling/clique_", use_clique=True)
    check_local(par, "ruling/clique_")
    q = par.eta + 6 * par.tau
    ensure(q > 0 and 45 * par.alpha == 102 * q, "clique slope")
    ensure(9 * 93 * par.alpha + 99 * par.beta == 12 * q, "clique at g = 93")
    print(f"Q = {q}. Summation gives 5(n - 1248) > 6(g - 93).")
    ensure(2079 - 9 * 92 == 1251 and 1248 % 3 == 0, "final case split")
    print("D >= 0 and 3 | n give n >= 1251.")


if __name__ == "__main__":
    main()
