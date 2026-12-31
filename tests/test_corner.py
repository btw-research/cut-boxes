"""Direct enumeration, balanced search and a second integer implementation."""
from itertools import product
import unittest

from corner import Result, at_sum, count, optimize, three_roots


def explicit(widths, cap):
    return sum(x + y + z <= cap for x, y, z in
               product(*(range(w + 1) for w in widths)))


class CornerTests(unittest.TestCase):
    def test_count(self):
        for widths in product(range(5), repeat=3):
            for cap in range(sum(widths) + 3):
                self.assertEqual(count(widths, cap), explicit(widths, cap))

    def test_all_affordable_boxes(self):
        # Try every allocation, including ones that leave money unused.
        for n in range(22):
            best = 0
            for a in range(n // 2 + 1):
                for b in range(n // 2 - a + 1):
                    for c in range(n // 2 - a - b + 1):
                        for d in range(n - 2*(a+b+c) + 1):
                            best = max(best, explicit((a, b, c), d))
            result = optimize(n)
            self.assertEqual(2*sum(result.widths) + result.cap, n)
            self.assertEqual(result.count, best)
            self.assertEqual(explicit(result.widths, result.cap), best)

    def test_search_balance(self):
        for n in range(512):
            # max returns the first maximizing sum on ties.
            scan = max((at_sum(n, s) for s in range(n//2 + 1)),
                       key=lambda b: b.count)
            self.assertEqual(optimize(n), scan)
            self.assertEqual(three_roots(n), scan)

    def test_big_integers(self):
        for k in (32, 53, 64, 127, 512, 1024, 4096):
            for offset in range(-8, 9):
                n = 2**k + offset
                result = optimize(n)
                self.assertEqual(three_roots(n), result)
                self.assertEqual(count(result.widths, result.cap), result.count)
                self.assertEqual(2*sum(result.widths) + result.cap, n)

    def test_zero_and_ties(self):
        self.assertEqual(optimize(0), Result((0, 0, 0), 0, 1))
        self.assertEqual(optimize(2), Result((0, 0, 0), 2, 1))
        self.assertEqual(count((0, 0, 1), 0), 1)

    def test_errors(self):
        for bad in (False, 1.0, None, -1, '5'):
            for f in (optimize, three_roots):
                with self.assertRaises(ValueError):
                    f(bad)
            with self.assertRaises(ValueError):
                count((1, 1, bad), 3)
            with self.assertRaises(ValueError):
                count((1, 1, 1), bad)
            with self.assertRaises(ValueError):
                at_sum(10, bad)
        with self.assertRaises(ValueError):
            at_sum(3, 2)
        for bad in ((0, 1), (0, 1, 2, 3), (1, 1, -1), [1, 2, 3]):
            with self.assertRaises(ValueError):
                count(bad, 2)


if __name__ == "__main__":
    unittest.main()
