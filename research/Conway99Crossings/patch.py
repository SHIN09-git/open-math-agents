"""Check the patch identities' two integer certificates. See patch.md."""

from collections import defaultdict
from dataclasses import replace

from excess import check_local
from ruling import read_ruling
from verify import BASE, ensure


def read_axes(prefix):
    """Read nonnegative prices on the two row and column projection bounds."""
    axes = defaultdict(dict)
    path = BASE / f"{prefix}axes.txt"
    for line in path.read_text(encoding="ascii").splitlines():
        row, col, *terms = line.split()
        grid = tuple(map(int, row)), tuple(map(int, col))
        for term in terms:
            tag, value = term.split("=")
            kind, s, t = tag
            key = kind, int(s), int(t)
            ensure(kind in ("r", "x") and s in "01" and int(t) in grid[int(s)], tag)
            ensure(int(value) > 0 and key not in axes[grid], term)
            axes[grid][key] = int(value)
    return axes


def main():
    prefix = "patch/bound_"
    par = replace(read_ruling(prefix, use_clique=True), use_patch=True, axes=read_axes(prefix))
    check_local(par, prefix)
    q = par.eta + 6 * par.tau
    ensure(q > 0 and 36 * par.alpha == 81 * q and 396 * par.beta == -7426 * q, "summation")
    ensure(8 * 2079 - 7426 == 9206 and 81 - 72 == 9, "conversion")
    print(f"Q = {q}. Summation gives 4D > 81g - 7426, hence 8n > 9206 + 9g.")
    ensure(2079 - 9 * 91 == 1260 and 9206 + 9 * 92 > 8 * 1254 and 1254 % 3 == 0, "split")
    ensure(9206 + 9 * 95 > 8 * 1257 and 2079 - 9 * 92 == 1251, "equality")
    print("D >= 0 and 3 | n give n >= 1257. Equality requires 92 <= g <= 94.")


if __name__ == "__main__":
    main()
