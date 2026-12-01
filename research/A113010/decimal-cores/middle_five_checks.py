"""Reproduce the middle-carry slice, a weighted base-five layer, and its period cutoff."""
import json
import sys
from pathlib import Path


def repeat_weighted(whole, partial, step, cycles, p):
    final_weight = pow(step,cycles,p)
    return (whole*(final_weight-1)*pow(step-1,-1,p)+final_weight*partial) % p


def main():
    path = Path(__file__).with_name("decimal_core_certificates.json")
    rows = json.loads(path.read_text(encoding="utf-8"))["length_and_residue_rows"]
    s, = (int(entry["s"]) for row in rows if row["a"] == 2
          for entry in row["both"] if entry["k"] == 411)
    p = 30_970_851_100_151
    a = 4096
    b = 2 * 10**411 - 411*s - 1024
    count = b-a
    target = 13_669_323_718_305
    inv_ten = pow(10, -1, p)
    inv_five = pow(5, -1, p)

    # A genuine subinterval of the original M, checked also digit by digit.
    k = 32768
    data = 2**k * pow(2, s-k, 5**k)
    if hasattr(sys, "get_int_max_str_digits") and 0 < sys.get_int_max_str_digits() < k:
        sys.set_int_max_str_digits(k)
    digits = str(data).zfill(k)
    assert len(digits) == k
    digit_sum = sum(map(int, digits))
    boundary = (8-data)*pow(inv_ten, k, p) % p
    subtotal = (8-digit_sum-boundary)*pow(9, -1, p) % p
    band = (subtotal-23_534_952_638_295) % p
    carry = 4_981_383_937_880
    running = 0
    for symbol in reversed(digits[:-a]):
        carry = (carry-int(symbol))*inv_ten % p
        running = (running+carry) % p
    assert (digit_sum,boundary,band) == (147920,425216606348,506240800238)
    assert (carry,running) == (boundary,band)

    # Geometric part of all carry columns below and above the last raw coefficient.
    x = pow(2,s,p)
    ta, tp, tb = (pow(inv_ten,j,p) for j in (a,p,b))
    constant = (8*(ta-tp)+x*(tp-tb))*pow(9,-1,p) % p
    assert constant == 11_442_982_541_639

    # Each phase is the low eight base-five digits at the corresponding column.
    q = 5**8
    period = 4*5**7
    cycles, rem = divmod(count,period)
    first = pow(2,s-a-1,q)
    initial_weight = pow(inv_five,a+1,p)
    phase, weight = first, initial_weight
    whole = partial = 0
    for i in range(period):
        if i == rem:
            partial = whole
        if i % 997 == 0:
            assert phase == pow(2,(s-a-1-i) % period,q)
        whole = (whole+weight*phase) % p
        phase = (phase+q*(phase % 2))//2
        weight = weight*inv_five % p
    assert phase == first
    step = pow(inv_five,period,p)
    low = repeat_weighted(whole,partial,step,cycles,p)

    # Recompute the same interval from the opposite endpoint. The phase now
    # doubles and the weight is multiplied by five at each step.
    reverse_phase = pow(2,s-b,q)
    reverse_weight = pow(inv_five,b,p)
    reverse_sum = reverse_partial = 0
    for i in range(period):
        if i == rem:
            reverse_partial = reverse_sum
        reverse_sum = (reverse_sum + reverse_weight*reverse_phase) % p
        reverse_phase = 2*reverse_phase % q
        reverse_weight = 5*reverse_weight % p
    assert repeat_weighted(reverse_sum,reverse_partial,pow(5,period,p),cycles,p) == low
    coefficient = (constant-low) % p
    required_high = (coefficient-target)*pow(q,-1,p) % p
    assert (rem,whole,partial) == (235817,27378836358288,28589562691832)
    assert (low,coefficient,required_high) == (24290874223849,18122959417941,13985080085351)

    # A period occurs among the 584-digit states. No two 585-digit states coincide.
    t = 4*5**584
    big_mod = 5**585
    assert pow(2,t,big_mod) == 1
    assert all(pow(2,t//f,big_mod) != 1 for f in (2,5))
    assert count < t and a+1+t//5 <= b and pow(2,t//5,5**584) == 1

    print(f"C[4097..32768] sum mod p = {band}; remaining target = {(target-band)%p}")
    print(f"M + full weighted remainder mod p = {constant}")
    print(f"All columns, low eight base-five digits, weighted sum mod p = {low}")
    print(f"M + {q} * higher mod p = {coefficient}; required higher = {required_high}")
    print("585-digit states are pairwise distinct; 584-digit states already repeat.")


if __name__ == "__main__":
    main()
