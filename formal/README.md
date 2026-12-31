# Check the optimizer

All statements below are in `Optimum.CornerSolver`. Start at the end
of [SolverFast.lean](Optimum/SolverFast.lean).

* `quick_witness` proves that the choice spends exactly the budget and
  attains the output. With `s = fastChoice n` the widths are the
  integer quotients `s/3`, `(s+1)/3` and `(s+2)/3`. The cap is `n-2*s`.
* `quick_max` proves that for every `n a b c d : ℕ` with
  `2*(a+b+c)+d ≤ n`, the number of triples `ways a b c d` is at most
  `quick n`. [SolverDefs](Optimum/SolverDefs.lean) defines `ways` as
  the cardinality of the filtered Cartesian product.
* `fastChoice_eq` connects the one-root choice to
  [the three-residue stopping rule](Optimum/SolverChoice.lean).
  [Balancing](Optimum/SolverBalance.lean) and the
  [comparison of successive sums](Optimum/SolverGrowth.lean) let
  `choice_optimal` cover every affordable sum, including zero.
* `quick_eq_solve` relates subtraction of one simplex to the full
  [inclusion-exclusion count](Optimum/Solver.lean).
  [SolverCount](Optimum/SolverCount.lean) uses a **strict** simplex
  bound. In Python `_simplex(c)` includes points of sum equal to `c`,
  so `_simplex(k-1)` corresponds to Lean's `simplex k`. Subtraction
  on Lean naturals stops at zero.

Nothing here proves a bound on machine time or verifies the Python
translation. See the [Python tests](../tests/test_corner.py) for the latter.

## Rebuild and replay

Install Git and Elan. From this directory run the following commands. The first build needs network access and several gigabytes for Lean 4.19.0 and the pinned Mathlib dependencies. Omit the cache command to build Mathlib from source.

```sh
lake exe cache get
lake build
lake env lean -j1 --run Replay.lean roots.txt
```

[Replay.lean](Replay.lean) inspects the [37 listed theorems](roots.txt) and their transitive axioms. It allows `propext`, `Classical.choice` and `Quot.sound`. It replays the local declarations they use against the listed Mathlib imports, then compares the types and values with the originals. Look for a final `replayed` line giving 37 theorems and 255 declarations.
