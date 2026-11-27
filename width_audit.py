"""Audit chiral collisions for cyclic interval subtraction, over all integer arrays.

Run with Python 3.9 or later.  The only bound is on the circumference n.
Each consistent difference equation is solved by integration around the
cycles of a rotation; no bound on the entries of the putative input is used.
"""

import argparse
from math import gcd, isqrt


def signature_solution(n, width, other_start, shift):
    """Return a generic solution of a-R_s a=I_0-R_s I_j, or None.

    All solutions differ by an arbitrary offset in each residue class modulo
    gcd(n,s). Each edge difference belongs to {-1,0,1}, so integrating from
    an anchor changes its value by at most n. Using anchors more than 2n
    apart forces all symmetries of this solution to preserve each residue
    class. Such symmetries persist for *every* choice of the free offsets.
    Thus this solution has only symmetries forced on the entire family.
    """
    d = gcd(n, shift)
    delta = [
        int(k < width) - int((k - shift - other_start) % n < width)
        for k in range(n)
    ]
    values = [0] * n
    for r in range(d):
        anchor = (4 * n + 1) * (r + 1)
        values[r] = anchor
        current = r
        while True:
            following = (current + shift) % n
            value = values[current] + delta[following]
            if following == r:
                if value != anchor:
                    return None
                break
            values[following] = value
            current = following
    return values


def is_chiral_and_aperiodic(values):
    """Directly inspect every nonidentity rotation and every reflection."""
    n = len(values)
    for h in range(n):
        if h and all(v == values[(i + h) % n] for i, v in enumerate(values)):
            return False
        if all(v == values[(h - i) % n] for i, v in enumerate(values)):
            return False
    return True


def width_witness(n, width):
    # Rotate coordinates so the first start is 0. A zero rotation cannot
    # witness a collision, because 0 < width < n and the starts differ.
    tested = 0
    for other_start in range(1, n):
        for shift in range(1, n):
            tested += 1
            values = signature_solution(n, width, other_start, shift)
            if values is not None and is_chiral_and_aperiodic(values):
                return True, tested
    return False, tested


def predicted(n, width):
    """Arithmetic classification, used only after testing for existence."""
    if any(n % d == 0 for d in range(3, isqrt(n) + 1)):
        return True
    return n >= 6 and n % 2 == 0 and (width % 2 == 0 or width == n // 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=30)
    bound = parser.parse_args().max_n
    if bound < 2:
        parser.error("--max-n must be at least 2")
    widths_tested = systems_tested = discrepancies = 0
    for n in range(2, bound + 1):
        found = []
        for width in range(1, n):
            exists, count = width_witness(n, width)
            widths_tested += 1
            systems_tested += count
            if exists:
                found.append(width)
            if exists != predicted(n, width):
                discrepancies += 1
                print(f"DISAGREEMENT n={n} b={width} observed={exists}")
        print(f"n={n:2d}  widths with chiral collisions: {found}")
    print(f"widths={widths_tested} systems={systems_tested} "
          f"disagreements={discrepancies}")
    return int(discrepancies != 0)


if __name__ == "__main__":
    raise SystemExit(main())
