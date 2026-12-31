# Choosing limits or counting a fixed allocation

A caller needs to reserve space for every feasible triple. Counting the whole box can waste space, and optimizing the wrong prices can leave the proposed table unaffordable. First establish which limits are fixed. A successful answer gives either an exact count of the caller's states or one affordable allocation with proof that no larger count fits.

## Trace the contract

Use [`src/corner.py`](src/corner.py) from a source checkout. Python 3.10 or later and the standard library suffice. There is no installation step.

- `count((a, b, c), d)` counts all integer triples with coordinates from zero through their respective limits and sum at most `d`. Endpoints count. The tuple contains three maximum values. A width of 3 gives **four** choices.
- `optimize(n)` chooses those limits. Use it only for the three-counter model with cost `2*(a+b+c) + d` at most `n`. The result holds `widths`, `cap` and `count`. It need not be the unique optimum.
- `at_sum(n, s)` balances widths whose sum is `s` and spends the remaining `n - 2*s` credits on the cap. At `s=1` the widths are `(0,0,1)`, so even an unlimited cap allows at most two states. See [all thirteen choices](examples/choices.py) at a budget of 25.
- `three_roots(n)` is an alternative integer implementation of the same optimization using three residue classes. For a new pricing model or another dimension stop and report the mismatch. [Applications](APPLICATIONS.md) explains what remains usable.

Use built-in nonnegative integers. Reject booleans, floats and negative limits. Catch `ValueError` on malformed inputs including an unaffordable width sum. Do not round a caller's costs or change the units.

## Call from a different project

From the repository root in a POSIX shell, set `caller` to another directory, such as `/tmp`.

```sh
repo=$PWD
caller=/tmp
(
  cd "$caller" || exit 1
  PYTHONPATH="$repo/src" python3 -BS - <<'PY'
from itertools import product
from corner import count, optimize, three_roots

budget = 24
best = optimize(budget)
print(best)
assert 2 * sum(best.widths) + best.cap == budget
assert best == three_roots(budget)
assert best.count == count(best.widths, best.cap)
ranges = [range(w + 1) for w in best.widths]
assert sum(sum(t) <= best.cap for t in product(*ranges)) == best.count
PY
)
```

Expect widths `(3, 3, 3)`, cap 6 and 54 states. At budget 26 those widths still win, the cap rises to 8 and only the triple `(3, 3, 3)` is lost. Direct enumeration checks the count for the chosen box. It cannot establish optimality on its own.

## Check a change

From the checkout root run

```sh
python3 -BS src/corner.py 25
PYTHONPATH=src python3 -BS examples/choices.py
PYTHONPATH=src python3 -BS -m unittest discover -s tests -v
```

Expect 60 states at total width 9 and all six [tests](tests/test_corner.py) to pass. No downloads or output files are needed. For counting changes use the direct triple loop on asymmetric widths too. For optimization changes check small budgets against every affordable allocation, including slack, zero and ties. Compare both solvers near large integer boundaries. Python can restrict conversion of very large decimal strings. Stay with integer arithmetic in memory.

For proof changes, read [the argument](README.md#why-only-two-candidates) and follow [the Lean replay](formal/README.md) from `formal/`. Allow several gigabytes for pinned tooling and dependencies. Lake writes under `.lake/`. The proof covers the mathematical algorithm and its optimality. Keep checking the Python implementation separately.

Record the revision and [citation](CITATION.cff). Follow [LICENSE](LICENSE) and [NOTICE](NOTICE) when using or adapting any part. Keep confidential details out of the public contact channel.
