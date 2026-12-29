"""Optional arithmetic checks for red_points.md, standard Python 3."""

from itertools import product

DEGREES = (1, 2, 3, 4, 6)


def require(ok):
    if not ok:
        raise ValueError("red point check failed")


def rows():
    tested = 0
    for cols in product(DEGREES, repeat=3):
        for x in product(range(11), repeat=3):
            slack = [12-2*d-sum(x)+k for d, k in zip(cols, x)]
            if min(slack) < 0:
                continue
            for u in DEGREES:
                values = [d+u-1+k for d, k in zip(cols, x)]
                total = sum(values)
                require(sum(slack) == 2*(15+3*u-total))
                for j, s in enumerate(slack):
                    require(s == 10-3*cols[j]-total+values[j]+2*u+sum(cols))
                tested += 1
    return tested


def linear():
    # Test affine identities at zero and the four coordinate vectors.
    tests = 0
    for g, e, total, degree in product(range(2), repeat=4):
        if g+e+total+degree > 1:
            continue
        parallel = 3*g+total
        columns = 2*(2*total-18)
        through = 2*(2*e-6)
        external = g+4*e-total
        slack = 12*10-3*through-parallel+external+2*degree+columns
        b = 60+degree-g
        m = 12*15+3*degree-parallel
        require(m == 3*b-total)
        require(2*m+slack == 8*(b-e))
        tests += 1
    return tests


def intersecting():
    # Four degrees, with no other red row or column. A crossing at
    # an off-axis cell would hit one of the two red lines.
    tested = 0
    for a, b, c, d in product(range(1, 5), repeat=4):
        outer = sum(i+j-1 for i, j in product((a, b), (c, d)))
        loss = sum(4-i for i in (a, b, c, d))
        require(outer == 28-2*loss)
        require((10*27+outer-11)//3 <= 95)
        tested += 1
    return tested


if __name__ == "__main__":
    print("Rows:", rows())
    print("Affine tests:", linear())
    print("Off-axis assignments:", intersecting())
