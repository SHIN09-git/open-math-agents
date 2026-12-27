"""Recheck the archived stars with Python integers, using adjugates and all nine rows.

This tests the finite second pass independently of the C++ elimination. It
does not establish that the traversal found every star. For that, see replay.py.
"""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import combinations
from math import isqrt

import replay
from prepare import F, DEN, prism, require

C = F // 3
POWER = F**8


def scalar(x, y):
    return sum(a * b for a, b in zip(x, y))


def divide(n, d):
    quotient, remainder = divmod(n, d)
    require(not remainder, "nonintegral division")
    return quotient


def square_class(det):
    value = divide(det * DEN, POWER)
    if value < 0:
        return False
    return isqrt(value)**2 == value or 7 * isqrt(value // 7)**2 == value


class Basis:
    """Successively border a nonsingular principal block B of a Gram matrix.

    Keep det(B) and adj(B), so no division is needed to test a further row.
    Also store the linear dependencies at the skipped positions.
    """
    def __init__(self, matrix):
        self.positive = True
        self.dependencies = []
        self.index = []
        self.det = 1
        self.adj = []
        # Put large diagonals first. This ordering need not agree with either search.
        for i in sorted(range(9), key=lambda j: -matrix[j][j]):
            v = tuple(matrix[i][j] for j in self.index)
            w = [scalar(row, v) for row in self.adj]
            t = matrix[i][i] * self.det - scalar(w, v)
            if t < 0:
                self.positive = False
                return
            if not t:
                if any(row[i] * self.det != sum(row[j] * x for j, x in zip(self.index, w))
                       for row in matrix):
                    self.positive = False
                    return
                self.dependencies.append((i, self.det, w))
                continue
            require(len(self.index) < 8, "rank exceeds eight")
            self.adj = [
                [divide(t * a + x * y, self.det) for a, y in zip(row, w)] + [-x]
                for x, row in zip(w, self.adj)
            ] + [[-x for x in w] + [self.det]]
            self.det = t
            self.index.append(i)

    def accepts(self, entries, diagonal):
        v = [entries[i] for i in self.index]
        for j, det, w in self.dependencies:
            if entries[j] * det != scalar(w, v):
                return False
        t = self.det * diagonal - sum(x * scalar(row, v) for row, x in zip(self.adj, v))
        if len(v) == 8:
            return t == 0
        if len(v) == 7:
            return square_class(t)
        return t >= 0


class Model:
    def __init__(self, case, table):
        self.rows = table.rows
        self.q = table.q
        self.masks = [sum(1 << i for i in row) for row in self.rows]
        self.labels = prism.case_colors(case)
        self.cap = {
            (i, j): 2 - (j in prism.NBR[i]) - (self.labels[i] == self.labels[j])
                    - len(prism.NBR[i] & prism.NBR[j])
            for i, j in combinations(range(36), 2)
        }
        self.dot = [tuple(sum(line[i] for i in row) for line in prism.U) for row in self.rows]

    def g(self, i, j):
        a, b, c, d, e, f = self.rows[j]
        v = self.dot[i]
        return C - v[a] - v[b] - v[c] - v[d] - v[e] - v[f]

    def single_star(self, ids, det, s, contacts):
        require(len(ids) == 9 and ids[0] == s and len(set(ids)) == 9, "bad star")
        require(all(0 <= x < len(self.rows) for x in ids), "bad index")
        counts = Counter(z for x in ids[1:] for z in self.rows[x])
        counts.update(self.rows[s])
        for p in self.rows[s]:
            counts.update(prism.NBR[p])
        require(all(counts[p] == 2 for p in range(36)), "incorrect demand")
        gram = [[0] * 9 for _ in range(9)]
        for i, x in enumerate(ids):
            gram[i][i] = self.q[x]
            if i:
                require(self.q[x] >= self.q[s] or prepare_h(self.rows[x]) >= 2, "centre rule")
                overlap = (self.masks[x] & self.masks[s]).bit_count()
                require(overlap == (i <= contacts), "wrong attachment")
        for i, j in combinations(range(9), 2):
            x, y = ids[i], ids[j]
            edge = not i or (i > contacts and i % 2 == 1 and j == i + 1)
            meet = (self.masks[x] & self.masks[y]).bit_count()
            require(meet <= 2 - edge - (i != 0), "excess common neighbours")
            if edge:
                for u, v in ((x, y), (y, x)):
                    for p in self.rows[u]:
                        require(sum(w == p or w in prism.NBR[p] for w in self.rows[v]) <= 1,
                                "incompatible edge")
            gram[i][j] = gram[j][i] = self.g(x, y) - edge * F
        require(all(4 * row[0] + sum(row[1:]) == 0 for row in gram), "star dependence")
        basis = Basis(gram)
        if not basis.positive:
            return None
        if len(basis.index) == 8:
            # Deleting the centre rather than a neighbour multiplies the determinant by 16.
            coeff = 16 if 0 not in basis.index else 1
            require(square_class(basis.det) and det * coeff * POWER == DEN * basis.det,
                    "wrong maximal minor")
        else:
            require(det == 0, "wrong singular marker")
        return basis

    def all_slots(self, s):
        masks = {((1 << i) | (1 << j)): (i, j)
                 for i, j in combinations(self.rows[s], 2) if self.cap[i, j] == 2}
        choices = {pair: [] for pair in masks.values()}
        for x, mask in enumerate(self.masks):
            pair = masks.get(mask & self.masks[s])
            if pair and self.q[s] * self.q[x] >= self.g(s, x)**2:
                choices[pair].append(x)
        return [opts for pair, opts in sorted(choices.items(), key=lambda t: (len(t[1]), t[0]))]

    def values(self, x, candidates):
        mask, dx = self.masks[x], self.q[x]
        good = 0
        entries = {}
        for i, z in enumerate(candidates):
            overlap = mask & self.masks[z]
            count = overlap.bit_count()
            if count > 2:
                continue
            if count == 2:
                p, q = (overlap & -overlap).bit_length() - 1, overlap.bit_length() - 1
                if self.cap[p, q] < 2:
                    continue
            value = self.g(x, z)
            if value * value <= dx * self.q[z]:
                good |= 1 << i
                entries[i] = value
        return good, entries

    def check(self, record, block):
        s, contacts = int(record["row"]), 6 - 2 * int(record["h"])
        slots = self.all_slots(s)
        cached = [dict() for _ in slots]
        stats = Counter(slots=len(slots))
        for line in block.splitlines():
            *ids, det = map(int, line.split())
            stats["read"] += 1
            basis = self.single_star(ids, det, s, contacts)
            if basis is None:
                stats["invalid"] += 1
                continue
            stats[f"rank{len(basis.index)}"] += 1
            for j, candidates in enumerate(slots):
                live = (1 << len(candidates)) - 1
                data = []
                for x in ids:
                    if not live:
                        break
                    if x not in cached[j]:
                        cached[j][x] = self.values(x, candidates)
                    ok, entries = cached[j][x]
                    data.append(entries)
                    live &= ok
                while live:
                    position = (live & -live).bit_length() - 1
                    stats["tests"] += 1
                    if basis.accepts([d[position] for d in data], self.q[candidates[position]]):
                        stats[f"pass{j+1}"] += 1
                        break
                    live &= live - 1
                else:
                    break
            else:
                raise ValueError(f"unresolved star {ids}")
        for col in replay.EXTEND:
            require(stats[col] == int(record[col]), f"mismatch at {replay.key(record)} in {col}")


def prepare_h(row):
    return sum(j in prism.NBR[i] for i, j in combinations(row, 2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=list("AB"))
    parser.add_argument("--orbit", type=int)
    args = parser.parse_args()
    if args.orbit is not None and not args.case:
        parser.error("choose --case with --orbit")
    tables, rows = replay.load_tables()
    sample = replay.select(rows, args.case, args.orbit)
    wanted = set(map(replay.key, sample))
    require(sample, "no selected centre")
    previous = None
    checked = 0
    for row, block in replay.from_archive(rows):
        case, index = replay.key(row)
        if (case, index) not in wanted:
            continue
        if previous != case:
            model = Model(case, tables[case])
            previous = case
        model.check(row, block)
        checked += 1
        if checked % 50 == 0 or checked == len(sample):
            print(f"Checked {checked}/{len(sample)} centres", flush=True)
    require(checked == len(sample), "missing block")
    replay.report(sample)
    print("Candidate verification only. No star search was run.")


if __name__ == "__main__":
    main()
