"""Integer check of the finite tables in InfiniteWindows.lean (Python 3)."""


def passing_offsets(w_mod9, e_mod9, e_mod6, first, last):
    result = []
    for j in range(-14, 29):
        for u in range(-16, 17):
            if not first <= (j, u) <= last:
                continue
            if not (2303 * (u - 1) <= 1000 * j + 267
                    and 1000 * j < 2303 * u + 267):
                continue
            base = (1 + w_mod9 * j + u) % 9
            exponent = 2 + (e_mod6 + j - 2) % 6
            if pow(base, exponent, 9) == (e_mod9 + j) % 9:
                result.append((j, u))
    return result


if __name__ == "__main__":
    original = passing_offsets(1, 1, 4, (-12, -4), (26, 11))
    other = passing_offsets(8, 8, 2, (-4, 0), (15, 6))
    assert original == [(-1, 0), (0, 0), (13, 6)]
    assert other == []
    print("w = 10^t, strip and mod 9:", original)
    print("Removing (0, 0) since (10^w)^E = 10^B leaves:", [p for p in original if p != (0, 0)])
    print("w = 8 * 10^t, strip and mod 9:", other)
