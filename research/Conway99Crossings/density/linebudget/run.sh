#!/usr/bin/env bash
# From density/linebudget run "bash run.sh" or "bash run.sh quick".
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ $# -gt 1 || ( $# -eq 1 && $1 != quick ) ]]; then
    echo 'Usage: bash run.sh [quick]' >&2
    exit 2
fi
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
compile() {
    "${CXX:-g++}" -std=c++20 -O3 -march=native -Wall -Wextra -pedantic "$1" -o "$work/$2"
}

compile fibres.cpp fibres
"$work/fibres" > "$work/fibres.txt"
diff -u fibre-counts.txt "$work/fibres.txt"
compile nine.cpp nine
python3 -B ../gap/check.py --list > "$work/graphs.txt"
"$work/nine" < "$work/graphs.txt" > "$work/cpp.txt" 2> "$work/cpp-counts.txt"
diff -u nine-counts.txt "$work/cpp-counts.txt"
diff -u high.txt "$work/cpp.txt"
python3 -B nine.py > "$work/python.txt" 2> "$work/python-counts.txt"
diff -u "$work/cpp-counts.txt" "$work/python-counts.txt"
diff -u "$work/cpp.txt" "$work/python.txt"
compile moments.cpp moments
"$work/moments" < "$work/python.txt" > "$work/moments.txt"
diff -u moment-counts.txt "$work/moments.txt"
if [[ ${1:-} == quick ]]; then
    echo 'Using the saved square transcript.'
    replay=square-counts.txt
else
    compile ../squares/search.cpp search
    replay="$work/run.txt"
    "$work/search" --branch --project --audit < cases.txt > "$replay"
    if ! cmp -s square-counts.txt "$replay"; then
        echo 'Intermediate counts differ. Checking coverage and open branches.' >&2
        cat "$replay" >&2
    fi
fi
python3 -B points.py "$replay" > "$work/points.txt"
diff -u points.txt "$work/points.txt"
cat "$work/points.txt"
echo 'All requested checks passed.'
