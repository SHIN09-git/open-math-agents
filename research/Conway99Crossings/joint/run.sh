#!/usr/bin/env bash
# Reproduce the new calculations in joint.md. The older square and
# local inequalities are checked by the commands linked in the proof.
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

python3 -B charges.py
"${CXX:-g++}" -std=c++20 -O3 -Wall -Wextra -pedantic ranges.cpp -o "$work/ranges"
"$work/ranges" > "$work/ranges.txt"
diff -u ranges.txt "$work/ranges.txt"
python3 -B points.py > "$work/pending"
diff -u pending.txt "$work/pending"
python3 -B grams.py < "$work/pending" > "$work/grams" 2> "$work/log" || {
    cat "$work/log" >&2
    exit 1
}
diff -u matrix-counts.txt "$work/log"
python3 -B lines.py < "$work/grams" > "$work/last"
diff -u last.txt "$work/last"
"${CXX:-g++}" -std=c++20 -O3 -march=native -Wall -Wextra -pedantic corners.cpp -o "$work/corners"
"$work/corners" "$work/individual" "$work/residual" < "$work/last" > "$work/counts"
diff -u corner-counts.txt "$work/counts"
python3 -B edges.py "$work/last" "$work/individual" "$work/counts"
python3 -B flat.py "$work/individual"
python3 -B grid_first.py "$work/residual"
python3 -B total.py "$work/counts"
