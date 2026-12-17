# A verified 73-point five-AP-free witness in [0,125]

The explicit zero-based set in witness.txt has 73 elements
and no five-term arithmetic progression of positive common
difference. Thus r5(126) and r5(127) are at least 73.
For the convention [1,N], add one to every coordinate.

The witness was found with a local tabu heuristic and is
validated independently below. The heuristic trajectory is
not part of the certificate. Every possible additional point
in [0,126] makes an AP if this witness is kept fixed, but
this proves no upper bound for any other choice of 73 points.
No claim of historical priority is made.

    sha256sum -c SHA256SUMS
    python3 -B verify.py
    g++ -std=c++17 -O2 -Wall -Wextra verify.cpp -o verify
    ./verify witness.txt
