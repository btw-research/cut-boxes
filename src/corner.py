"""Maximize the count of integer triples in a box with one corner cut.

Inputs are integers N>=0. Pay two per unit of box range, and one per
unit of the upper bound on the sum after anchoring at the lower corner.
The number of big-integer operations is independent of N.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import isqrt


@dataclass(frozen=True)
class Result:
    widths: tuple[int, int, int]
    cap: int
    count: int


def _simplex(c: int) -> int:
    return 0 if c < 0 else (c+1)*(c+2)*(c+3)//6


def _natural(n: int) -> None:
    if type(n) is not int or n < 0:
        raise ValueError("Expected a nonnegative integer")


def count(widths: tuple[int, int, int], cap: int) -> int:
    """Inclusion-exclusion on the three coordinate limits, endpoints included."""
    if not isinstance(widths, tuple) or len(widths) != 3:
        raise ValueError("Expected a tuple of three widths")
    for width in widths:
        _natural(width)
    _natural(cap)
    x, y, z = (i+1 for i in widths)
    return (_simplex(cap) - _simplex(cap-x) - _simplex(cap-y) - _simplex(cap-z)
            + _simplex(cap-x-y) + _simplex(cap-y-z) + _simplex(cap-z-x)
            - _simplex(cap-x-y-z))


def at_sum(n: int, s: int) -> Result:
    """Balance three widths of sum s. Use the rest of the budget for the cap."""
    _natural(n)
    _natural(s)
    if 2*s > n:
        raise ValueError("Widths cost more than the budget")
    a, r = divmod(s, 3)
    widths = (a, a + (r == 2), a + (r >= 1))
    cap = n - 2*s
    return Result(widths, cap, count(widths, cap))


def _ceil_div(a: int, b: int) -> int:
    return -(-a // b)


def _stop(n: int, r: int) -> int:
    """First stopping index congruent to r, allowing an index past the budget."""
    # In the late region b<=2a+2, the sequence is nonincreasing.
    late = max(0, _ceil_div(n - 2*r - 2, 8))
    # Else t=9a+3r-n. There is a strict gain whenever t <= -3.
    lo = max(0, _ceil_div(n - 3*r - 2, 9))
    if lo >= late:
        return 3*late + r
    # For t>=-2 the sign of the loss minus gain is that of 241a^2+B a+C.
    h = 3*r - n
    b = 54*h + 135 - 2*(2+r)
    c = 3*h*h + 15*h + 20 - 2*(1 << r)
    if (241*lo + b)*lo + c >= 0:
        return 3*lo + r
    disc = b*b - 4*241*c
    ceil_root = isqrt(disc - 1) + 1
    a = _ceil_div(-b + ceil_root, 2*241)
    return 3*min(a, late) + r


def optimize(n: int) -> Result:
    """An optimal box with one integer square root and one simplex."""
    if type(n) is not int or n < 0:
        raise ValueError("Expected a nonnegative integer budget")
    t = n + 8
    grid = (81*t + isqrt(54*t*t)) // 241
    s = max(0, grid-3)
    a, b, c = s//3, (s+1)//3, (s+2)//3
    d = n - 2*s
    cut = s-d
    # Take the next sum only on a strict gain.
    if (s < n//2 and d > 2*a + 2
            and (cut < -2 or 3*cut*cut + 15*cut + 20 < 2*(b+1)*(c+1))):
        s += 1
        a, b, c = b, c, a+1
        d -= 2
        cut += 3
    value = (a+1)*(b+1)*(c+1) - _simplex(cut-1)
    return Result((a, b, c), d, value)


def three_roots(n: int) -> Result:
    """An optimal box and exact lattice count, with at most three square roots."""
    if type(n) is not int or n < 0:
        raise ValueError("Expected a nonnegative integer budget")
    s = min(n//2, _stop(n, 0), _stop(n, 1), _stop(n, 2))
    return at_sum(n, s)


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("budget", nargs="?", default=1000, type=int)
    args = cli.parse_args()
    if args.budget < 0:
        cli.error("budget must be nonnegative")
    print(optimize(args.budget))
