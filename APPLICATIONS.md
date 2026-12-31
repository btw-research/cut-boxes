# Which limits can you change?

## Allocate counter limits

A state table uses three counters starting at zero. You choose each limit and a cap on their sum. If each unit on a counter limit costs two and each unit of cap costs one, pass the available credits to [`optimize`](src/corner.py). It returns one affordable set of limits with the largest possible number of states. [The proof](formal/README.md) also compares it with choices that leave credits unspent.

Changing the prices or the number of counters changes the optimization problem. If a counter has a required minimum range, the unconstrained choice might be infeasible. Count a specific allocation instead.

## Count a fixed table

Given limits `(a, b, c)` and a cap `d`, [`count`](src/corner.py) gives the exact number of distinct states you can index. Compare 60 with 47 in [the budget example](examples/choices.py) before buying an extra step. Use the count to size a dense table only if you also have a way to map the allowed triples to consecutive indices.

[The tests](tests/test_corner.py) enumerate small inputs directly. The library does not assign indices, report byte usage or predict how many states a process will visit.

## Size a polynomial basis

A monomial $x^i y^j z^k$ is a triple of exponents. Give [`count`](src/corner.py) the three maximum degrees and the maximum total degree. For limits 3, 3, 3 and total degree 7 there are 60 terms, including the constant. The [missing corner calculation](README.md#count-the-missing-corner) removes exactly four terms. Subtract one if you intend to omit the constant.

This count says how many columns a complete basis needs. Correlation between features, conditioning and prediction quality need separate checks. Use the optimizer only when its two prices describe your choice of degrees.
