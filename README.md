# Cut Boxes

Use Python to count triples of nonnegative integers with separate limits and a shared cap. Given a budget for those limits, find a box that admits as many triples as possible.

## When does buying a bigger box hurt?

Suppose you need a table of three counters that start at zero. A step on any one counter's limit costs two credits. A step on the cap for their **sum** costs one. With 25 credits you can fit 60 states. Raising one counter's limit by one leaves room for just 47, because you have to lower the cap by two.

## What's inside

- [Python library and command](src/corner.py) for counting a given box and finding an optimal one with a single integer square root.
- [Budget comparison](examples/choices.py) and [tests](tests/test_corner.py) against direct counts and a second integer solver.
- [Lean proof](formal/README.md) that the result is affordable and no other allocation admits more triples. See [Applications](APPLICATIONS.md) for counter tables and polynomial features.

## Count the missing corner

Buy three limits of 3 and a sum cap of 7. The price is $2(3+3+3)+7=25$. Each counter can take four values because zero counts. Of $4^3=64$ triples, only $(3,3,3)$ and the three arrangements of $(3,3,2)$ exceed the cap. That leaves 60.

Here are three ways to spend all 25 credits. A width is the highest counter value, so width 1 admits just 0 and 1.

| Width sum | Widths | Sum cap | Before cap | Admitted |
| ---: | --- | ---: | ---: | ---: |
| 8 | 2, 3, 3 | 9 | 48 | 48 |
| 9 | 3, 3, 3 | 7 | 64 | 60 |
| 10 | 3, 3, 4 | 5 | 80 | 47 |

## Quick start

From the checkout root with Python 3.10 or later and its standard library, run

```sh
python3 -BS src/corner.py 25
```

```text
Result(widths=(3, 3, 3), cap=7, count=60)
```

This is one optimal choice. The count includes triples on the boundary. A different budget can produce ties. At two credits, buying only a cap and buying a width with cap zero both admit just the origin.

## Choose a calculation

[Allocate counter limits](APPLICATIONS.md#allocate-counter-limits) with `optimize(N)`. To compare allocations at a fixed total width $s$, `at_sum(N, s)` spreads that width as evenly as possible and spends the rest on the sum cap. [Count a fixed table](APPLICATIONS.md#count-a-fixed-table) or [size a polynomial basis](APPLICATIONS.md#size-a-polynomial-basis) with `count((a, b, c), d)`. This last call needs no prices.

```sh
PYTHONPATH=src python3 -BS examples/choices.py
python3 -BS src/corner.py 1000
```

The first command compares all 13 possible width sums at 25 credits. Only sum 9 attains 60. The second gives widths 122, 122 and 122, cap 268 and **1,699,167** states. You can check the latter by subtracting $98\times99\times100/6$ from $123^3$.

### Check a small budget by hand

**Keep going past the last box that fits uncut.** At 25 credits that box admits 48 states. The next box loses four at the corner but still admits 60.

1. Try every total width $s$ from zero through $\lfloor N/2\rfloor$. Set the cap to $N-2s$.
2. Divide $s$ by three. Give each width the quotient, then give one extra step to as many different widths as the remainder requires.
3. For each first counter value $x$ and second value $y$ within their limits, add $\max(0,1+\min(c,d-x-y))$. This counts the allowed values of the last counter, including zero. Compare the totals, keeping any ties.

At 25 credits those totals in order are `1, 2, 4, 8, 12, 18, 27, 36, 48, 60, 47, 20, 4`. The proof below explains why one balanced box for each sum suffices and how to skip the scan.

## Why only two candidates?

Choose nonnegative integers $a,b,c,d$ with $2(a+b+c)+d\le N$. Count all nonnegative integer triples satisfying

$$
x\le a,\qquad y\le b,\qquad z\le c,\qquad x+y+z\le d.
$$

1. At fixed $s=a+b+c$, spend any slack on $d=N-2s$. Moving one unit
   from a longest width to a shortest width when they differ by at
   least two never reduces the count. To see it, hold the third
   coordinate and the sum of the other two fixed. Each lost pair
   using the old maximum has a replacement using the new maximum on
   the shorter axis. End with widths differing by at most one.
2. The count along these balanced boxes increases to its first
   maximum and then never increases again. The [rounding proof](formal/Optimum/SolverFast.lean)
   bounds the first maximizing sum using the gain of a new face
   and the loss at the cut. Put $t=N+8$ and
   $s_0=\max(0,\lfloor(81t+\sqrt{54t^2})/241\rfloor-3)$.
   The first maximizing sum is $s_0$ or $s_0+1$. Take the latter only
   if affordable and strictly better. [`optimize`](src/corner.py) uses
   integer square root and an integer comparison.
3. At this optimum the cut removes only a single corner simplex.
   With $k=\max(0,3s-N)$, subtract $k(k+1)(k+2)/6$ from
   $(a+1)(b+1)(c+1)$. For other boxes, cuts can cross several faces.
   `count` handles them with the usual stars and bars and
   inclusion-exclusion formula.

The [Lean statements](formal/README.md) cover every nonnegative integer budget. The Python translation is checked separately. The fixed-box calculation uses [inclusion and exclusion](https://ayong.web.illinois.edu/Fall2026Math413/lecture16-fall2026.html). Give the unused part of the sum cap its own slack variable to turn the inequality into an equality.

## Limits

The optimizer requires exactly three counters and prices of two per width step and one per cap step. If the cap costs two per step, the 60-state choice costs 32 credits. A fourth counter needs a different solver.

Use nonnegative Python integers and a tuple of three widths. Floats, booleans, negative arguments and $2s>N$ in `at_sum` raise `ValueError`. The fast solver performs a bounded number of integer operations. Larger numbers still cost more to manipulate, and Python can limit conversion of very long decimal strings.

## Reproduce and adapt

```sh
PYTHONPATH=src python3 -BS -m unittest discover -s tests -v
```

The six tests include every affordable box through budget 21, every balanced choice through 511 and comparisons with `three_roots` near selected powers of two up to $2^{4096}$. The [caller guide](AGENTS.md) shows how to change an input and check a result by enumeration. See [proof replay](formal/README.md) to check the bound.

## Credit and terms

Nick Oak, with assistance from OpenAI Codex on the mathematics, proofs,
software and writing. This work has not been peer reviewed.
See [citation details](CITATION.cff) and [NOTICE](NOTICE).
Original code, including Lean proofs and examples, uses
[PolyForm Noncommercial 1.0.0](LICENSE). Original prose uses
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
For separate commercial software terms, open a
[public issue](https://github.com/btw-research/cut-boxes/issues)
with non-confidential details only.
