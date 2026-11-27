"""Finite counterexample search and exact n=4 audit for circular interval decrements.

Run with Python 3.10+ using only its standard library:
    python necklace_audit.py
All data and loop bounds are contained in this file. No floating point is used.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt


def check(condition, evidence):
    if not condition:
        raise AssertionError(evidence)


def rotate(word, shift):
    shift %= len(word)
    return word[-shift:] + word[:-shift]


def reflect(word, axis):
    return tuple(word[(axis - k) % len(word)] for k in range(len(word)))


def interval(n, start, width):
    return tuple(int((k - start) % n < width) for k in range(n))


def subtract(left, right):
    return tuple(x - y for x, y in zip(left, right))


def smallest_factor(n):
    return next((p for p in range(2, isqrt(n) + 1) if n % p == 0), n)


def large_factor(n):
    return next((d for d in range(3, isqrt(n) + 1) if n % d == 0), None)


def rotation_representatives(n, alphabet_size):
    # A direct enumeration has no dependency on necklace generation formulas.
    seen = set()
    for word in product(range(alphabet_size), repeat=n):
        if word not in seen:
            seen.update(rotate(word, s) for s in range(n))
            yield word


def audit_alphabet(alphabet_size, max_n):
    stats = Counter()
    for n in range(2, max_n + 1):
        masks = {b: [interval(n, j, b) for j in range(n)] for b in range(1, n)}
        must_be_reflective = smallest_factor(n) == n or n == 4
        for word in rotation_representatives(n, alphabet_size):
            periods = {s for s in range(n) if rotate(word, s) == word}
            aperiodic = len(periods) == 1
            stats["sources"] += 1
            stats["aperiodic"] += int(aperiodic)
            axes_seen = set()
            witness_gcd = n
            widths_seen = set()
            for width, intervals in masks.items():
                children = [subtract(word, mask) for mask in intervals]
                start_by_child = {child: i for i, child in enumerate(children)}
                check(len(start_by_child) == n, (word, width, "same unrotated children"))
                stats["decrements"] += n
                for j, child in enumerate(children):
                    for s in range(n):
                        # The test defining a witness uses full tuples, not Fourier data.
                        i = start_by_child.get(rotate(child, s))
                        if i is None or i >= j:
                            continue
                        stats["witnesses"] += 1
                        h = (i + j + width - 1) % n
                        diff = subtract(word, reflect(word, h))
                        check(rotate(diff, s) == diff, (word, width, i, j, s, "residual"))
                        if aperiodic:
                            stats["aperiodic_witnesses"] += 1
                            axes_seen.add(h)
                            widths_seen.add(width)
                            witness_gcd = gcd(witness_gcd, s)
                        else:
                            check(s in periods and (j + s) % n == i,
                                  (word, width, i, j, s, "periodic"))
            if axes_seen:
                stats["ambiguous_aperiodic"] += 1
                stats["multiwidth_aperiodic"] += int(len(widths_seen) >= 2)
                check(len(axes_seen) == 1, (word, axes_seen, "axes"))
                h = next(iter(axes_seen))
                mirror = reflect(word, h)
                diff = subtract(word, mirror)
                check(rotate(diff, witness_gcd) == diff, (word, h, witness_gcd))
                core = tuple(min(x, y) for x, y in zip(word, mirror))
                positive_residual = subtract(word, core)
                check(reflect(core, h) == core and
                      rotate(positive_residual, witness_gcd) == positive_residual,
                      (word, h, "symmetric decomposition"))
                if must_be_reflective or witness_gcd == 1:
                    check(mirror == word, (word, h, witness_gcd, "missing reflection"))
                if all(reflect(word, t) != word for t in range(n)):
                    stats["chiral_ambiguous_aperiodic"] += 1
                    if 1 in widths_seen:
                        check(large_factor(n) is not None, (word, "single-site chiral"))
    return stats


def affine_row(n, k, ell, rhs=0):
    row = [Fraction(0)] * (n + 1)
    row[k] += 1
    row[ell] -= 1
    row[-1] = Fraction(rhs)
    return row


def echelon(rows):
    """Compute a row-space basis for the full augmented matrix, exactly over Q."""
    rows = [row[:] for row in rows]
    pivots = []
    for col in range(len(rows[0])):
        idx = len(pivots)
        pivot_row = next((r for r in range(idx, len(rows)) if rows[r][col]), None)
        if pivot_row is None:
            continue
        rows[idx], rows[pivot_row] = rows[pivot_row], rows[idx]
        divisor = rows[idx][col]
        rows[idx] = [x / divisor for x in rows[idx]]
        for r, row in enumerate(rows):
            if r != idx and row[col]:
                rows[r] = [x - row[col] * y for x, y in zip(row, rows[idx])]
        pivots.append(col)
    return list(zip(pivots, rows))


def implied(basis, row):
    for pivot, ref in basis:
        factor = row[pivot]
        row = [x - factor * y for x, y in zip(row, ref)]
    return not any(row)


def symbolic_length_four():
    """Cover every rational (even real) source through its affine equations."""
    n = 4
    stats = Counter()
    for b in range(1, n):
        for i in range(n):
            for j in range(i + 1, n):
                for s in range(n):
                    h = (i + j + b - 1) % n
                    delta = subtract(interval(n, i, b), rotate(interval(n, j, b), s))
                    basis = echelon([affine_row(n, k, (k - s) % n, delta[k])
                                     for k in range(n)])
                    if any(pivot == n for pivot, _ in basis):
                        stats["inconsistent"] += 1
                        continue
                    # Check if this entire affine solution space forces any period.
                    uniform_period = any(
                        all(implied(basis, affine_row(n, k, (k - p) % n))
                            for k in range(n)) for p in range(1, n))
                    if uniform_period:
                        stats["forces_nontrivial_period"] += 1
                        continue
                    forced_mirror = all(implied(basis, affine_row(n, k, (h - k) % n))
                                        for k in range(n))
                    check(forced_mirror, ("n=4 affine space", b, i, j, s))
                    stats["forces_stated_mirror"] += 1
    check(sum(stats.values()) == 72, stats)
    return stats


def examples():
    a = (0, 1, 1, 2, 1, 2, 1, 2)
    n = len(a)
    check(all(rotate(a, s) != a for s in range(1, n)), a)
    check(all(reflect(a, h) != a for h in range(n)), a)
    for b, i, j in [(2, 2, 6), (4, 2, 4)]:
        left = subtract(a, interval(n, i, b))
        right = subtract(a, interval(n, j, b))
        shifts = [s for s in range(n) if left == rotate(right, s)]
        check(shifts and (i + j + b - 1) % n == 1, (a, b, i, j, shifts))
        print(f"n=8 b={b} starts={i},{j} shifts(right->left)={shifts} h=1")
    composites = 0
    shortest_widths = Counter()
    for n in range(6, 101):
        p = smallest_factor(n)
        if p == n:
            continue
        d = n // p
        base = tuple(1 + int(k % d == 0) for k in range(n))
        a = tuple(base[k] + int(k == d - 1) for k in range(n))
        left = subtract(a, interval(n, 0, d))
        right = subtract(a, interval(n, d - 1, d))
        check(set(a) == {1, 2} and min(left + right) >= 0, (n, "two positive levels"))
        check(left == rotate(right, -d), (n, "missing composite witness"))
        check(all(rotate(a, s) != a for s in range(1, n)), (n, "unexpected period"))
        check(all(reflect(a, h) != a for h in range(n)), (n, "unexpected mirror"))
        composites += 1
        d = large_factor(n)
        if d is not None:
            b, i, j, s = 1, 1, 1 + d, d
            small = tuple(1 + int(k % d == 0 or k in (i, j)) for k in range(n))
        else:
            check(n % 2 == 0, n)
            b, i, j, s = 2, 0, 2, 2
            small = tuple(1 + k % 2 + int(k < 4) for k in range(n))
        left = subtract(small, interval(n, i, b))
        right = subtract(small, interval(n, j, b))
        check(rotate(right, s) == left, (n, "shortest-width family", b))
        check(all(reflect(small, h) != small for h in range(n)), (n, b, "mirror"))
        check(all(rotate(small, t) != small for t in range(1, n)), (n, b, "period"))
        shortest_widths[b] += 1
    print(f"two-level composite family n<=100: {composites} chiral aperiodic witnesses")
    print(f"shortest-width constructions n<=100: {dict(sorted(shortest_widths.items()))}")


if __name__ == "__main__":
    for alphabet_size, max_n in [(2, 15), (3, 10)]:
        counts = audit_alphabet(alphabet_size, max_n)
        print(f"alphabet={alphabet_size}, 2<=n<={max_n}: {dict(sorted(counts.items()))}")
    print(f"symbolic n=4: {dict(sorted(symbolic_length_four().items()))}")
    examples()
    print("PASS")
