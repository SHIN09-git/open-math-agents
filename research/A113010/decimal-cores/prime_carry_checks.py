"""Integer checks for the prime-power carry calculation at d = 2 * 10**411.

Run next to decimal_core_certificates.json with Python 3.8+.
No step constructs 2**s. The printed middle value is the target for divisibility.
"""

import json
from pathlib import Path


def power_frame(e, precision):
    """Return lo, hi, place with lo*10**place <= 10**precision*2**e <= hi*10**place."""
    scale = 10**precision
    lo = hi = scale
    place = 0
    for bit in bin(e)[2:]:
        multiplier = 2 ** int(bit)
        high = multiplier * hi * hi
        if high >= 100 * scale**2:
            shift = 2
        elif high >= 10 * scale**2:
            shift = 1
        else:
            shift = 0
        denominator = scale * 10**shift
        lo = multiplier * lo * lo // denominator
        hi = high // denominator + 1
        place = 2 * place + shift
    return lo, hi, place


def digit_sum(n):
    return sum(map(int, str(n)))


def main():
    rows = json.loads(Path(__file__).with_name("decimal_core_certificates.json").read_text(
        encoding="utf-8"))["length_and_residue_rows"]
    s, = (int(entry["s"]) for row in rows if row["a"] == 2
          for entry in row["both"] if entry["k"] == 411)
    p = 30_970_851_100_151
    length = 2 * 10**411 - 411 * s
    e, remainder = divmod(s, p)
    assert remainder == 0

    root_residue = pow(2, e, 10*p)
    head_mod, unit = divmod(root_residue, 10)
    assert (head_mod, unit) == (211_383_373_770, 8)
    checksum = (head_mod + unit) % p
    total_target = checksum * pow(9, -1, p) % p

    low_width = 4096
    low_block = pow(2, s, 10**low_width)
    low_sum = digit_sum(low_block)
    boundary = (unit - low_block) * pow(pow(10, low_width, p), -1, p) % p
    low_carries = (unit - low_sum - boundary) * pow(9, -1, p) % p
    assert (low_sum, low_block % p, boundary, low_carries) == (
        18_530, 25_887_879_838_254, 4_981_383_937_880, 23_534_952_638_295)

    # Check each low column against its actual digit. Only column zero has
    # a nonzero raw coefficient modulo p in this range.
    inverse_ten = pow(10, -1, p)
    carry = carry_sum = 0
    for i, digit in enumerate(reversed(str(low_block).zfill(low_width))):
        raw = unit if i == 0 else 0
        carry = (raw + carry - int(digit)) * inverse_ten % p
        carry_sum = (carry_sum + carry) % p
    assert (carry, carry_sum) == (boundary, low_carries)

    high_width = 1024
    precision = 1450
    lo, hi, place = power_frame(s, precision)
    shift = 10**(high_width - 1)
    scale = 10**precision
    high_block = lo * shift // scale
    assert place == length - 1 and hi * shift < (high_block + 1) * scale
    assert len(str(high_block)) == high_width
    high_sum = digit_sum(high_block)
    assert (high_sum, high_block % p) == (4459, 6_052_258_270_498)
    q, remainder = divmod(high_block - high_sum, 9)
    high_carries = q % p
    assert remainder == 0 and high_carries == 672_473_140_671
    high_quotient = high_block
    direct_sum = 0
    for _ in range(high_width):
        high_quotient //= 10
        direct_sum += high_quotient
    assert direct_sum == q

    middle_constant = (checksum - 9*(low_carries + high_carries)) % p
    middle_target = (total_target - low_carries - high_carries) % p
    assert (total_target, middle_constant, middle_target) == (
        6_905_898_397_120, 30_111_360_164_292, 13_669_323_718_305)
    assert 9 * middle_target % p == middle_constant

    small_precision = 80
    lo, hi, power_order = power_frame(p, small_precision)
    assert 10**small_precision <= lo <= hi < 10**(small_precision+1)
    assert power_order == 9_323_155_172_388
    print(f"lowest {low_width} digits: sum = {low_sum}, carries mod p = {low_carries}")
    print(f"highest {high_width} digits: sum = {high_sum}, carries mod p = {high_carries}")
    print(f"(S(2^s) + 9 * middle carries) mod p = {middle_constant}")
    print(f"middle carry residue REQUIRED for divisibility = {middle_target}")
    print(f"decimal order of 2^p = {power_order}")


if __name__ == "__main__":
    main()
