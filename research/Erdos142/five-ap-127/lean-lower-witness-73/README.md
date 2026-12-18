# Lean kernel certificate for the 73-point five-AP-free witness

Run lake env lean Witness.lean with official Lean 4.24.0. The input is the
previously published list witness.txt. The theorem witness_exists states
that an explicit list has 73 distinct entries in [0,125] and contains no
five-term arithmetic progression of positive step, proving lower bounds
at lengths 126 and 127. The kernel checks exact decoding of the fast bit
mask, all feasible finite progressions and the bounds reducing arbitrary
natural progressions to that search. No maximality, historical novelty,
or global upper bound is claimed.
