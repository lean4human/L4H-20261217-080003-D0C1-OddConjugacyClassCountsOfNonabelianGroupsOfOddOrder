"""Export first and last sweep windows at each of the two published lengths."""

from bisect import bisect_right
from functools import cache
from math import gcd, isqrt

from sweep import SETTINGS, constants, rows, starting


@cache
def is_prime(n):
    return n == 2 or n > 2 and n % 2 == 1 and all(
        n % divisor for divisor in range(3, isqrt(n) + 1, 2)
    )


def select_windows(length, center):
    anchor, low, high, maximum_f = SETTINGS[length]
    assert low <= center < high and center % 6 == 1
    A, B = starting(length)
    T, _, _, _ = constants(length)
    N = 9 ** length
    S = anchor * N
    first_width, second_width = 11 * (N - 1) // 8, N - 1
    families = []
    for adjustment in ((-1, 0, 1) if length == 6 and center < 30_000 else (0,)):
        shifted = center + 48 * adjustment
        r = shifted + 8
        options = [f for f in range(1, maximum_f + 1, 2)
                   if 9 * f < r and gcd(r, f) == 1 and is_prime(1 + f * (r - 9 * f))]
        for word, a, b in rows(length):
            c = (A - B) // 2 - 8 * (a - b)
            offset_at_one = (a - S) * shifted + 8 * (b - S) - 3 * T * adjustment
            lower_at_one = offset_at_one - r * first_width - shifted * second_width + shifted * r
            upper_at_one = offset_at_one - shifted * r
            lower_slope = c + 8 * (second_width - r)
            upper_slope = c + 8 * r
            assert lower_slope > 0 and upper_slope > 0
            families.append((r, options, word, a, b, c, adjustment, offset_at_one,
                             lower_at_one, upper_at_one, lower_slope, upper_slope))

    cursor = 0
    intervals = []
    while cursor < 3 * T:
        candidate = None
        for family in families:
            r, options, word, a, b, c, adjustment, offset_at_one, lo, hi, ls, us = family
            position = bisect_right(options, 1 + (cursor - lo) // ls)
            if position == 0:
                continue
            f = options[position - 1]
            left = lo + (f - 1) * ls
            right = hi + (f - 1) * us
            if right < cursor or candidate is not None and right <= candidate[1]:
                continue
            assert left <= cursor
            s = r - 8 * f
            offset = offset_at_one + (f - 1) * c
            start = s * (A - 16 * a) + 8 * f * (B - 16 * b)
            assert T * center + 8 * (B - 16 * S) - start == 16 * offset
            assert left == offset - r * first_width - s * second_width + s * r
            assert right == offset - s * r
            q = 1 + f * (r - 9 * f)
            assert 0 < s <= first_width + 1 and r <= second_width + 1
            assert f > 0 and f % 2 == 1 and gcd(s, r) == 1 and (q - 1) % (3 * f) == 0
            candidate = (left, right, word, adjustment, f)
        assert candidate is not None, (length, center, cursor)
        intervals.append(candidate)
        cursor = candidate[1] + 1
    return 3 * T, intervals


def main():
    print("import SweepWindow")
    print()
    print("open SweepResidue")
    print()
    print("set_option maxHeartbeats 2000000")
    print("set_option maxRecDepth 8192")
    for length, (_, low, high, _) in SETTINGS.items():
        first = low + (1 - low) % 6
        last = high - 1 - (high - 2) % 6
        for center in (first, last):
            stop, intervals = select_windows(length, center)
            print(f"\n-- Length {length}, center {center}, {len(intervals)} intervals.")
            print(f"theorem boundary_{length}_{center} : windowCovered 0 {stop}")
            print("    [")
            print(",\n".join(f"      ({lo}, {hi})" for lo, hi, *_ in intervals))
            print("    ] = true := by decide +kernel")
            print(f"#print axioms boundary_{length}_{center}")


if __name__ == "__main__":
    main()
