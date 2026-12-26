"""Compare the bin test with literal signed matrix squaring, using integer arithmetic."""
from collections import Counter
from itertools import combinations, product
import json
from random import Random
from check_adaptive import cycles, right
from crosscheck import sign


def direct(n, axes, weights):
    d = 1 << n
    # Compute A^2 + ||x||^2 I on every column without the pair formula.
    squared = sum(x*x for x in weights)
    matrix = Counter()
    for t in range(d):
        matrix[t, t] += squared
        for i, x in zip(axes, weights):
            u = i ^ t
            w = x * sign(n, i, t)
            for j, y in zip(axes, weights):
                matrix[t, u ^ j] += w * y * sign(n, j, u)
    return {k: v for k, v in matrix.items() if v}


def coefficients(n, axes):
    # Position (t,u) records the polynomial entry in column t, row u.
    terms, gram = {}, Counter()
    for i, j in combinations(axes, 2):
        count = 0
        for t in range(1 << n):
            a = sign(n, j, t) * sign(n, i, t ^ j)
            b = sign(n, i, t) * sign(n, j, t ^ i)
            if a == b:
                terms.setdefault((t, t ^ i ^ j), []).append((i, j, a))
                count += 1
        assert (count == 0) == right(n, i, j)
        if count:
            gram[i, j] = count
    # The squared coefficient of one pair is untouched by every other pair.
    for group in terms.values():
        assert len({x for i, j, _ in group for x in (i, j)}) == 2*len(group)
    return terms, gram


def check(n, axes, rng):
    terms, gram = coefficients(n, axes)
    def residual(values):
        x = dict(zip(axes, values))
        m = {k: 2*sum(s*x[i]*x[j] for i, j, s in row) for k, row in terms.items()}
        return {k: v for k, v in m.items() if v}
    for _ in range(3):
        values = [rng.randint(-4, 4) for _ in axes]
        assert residual(values) == direct(n, axes, values)
    quiet = set()
    for pattern in product((-1, 1), repeat=len(axes)):
        if not residual(pattern):
            quiet.add(pattern)
    if not gram:
        assert len(quiet) == 1 << len(axes)
    else:
        i = axes.index(next(iter(gram))[0])
        for w in quiet:
            assert (w[:i] + (-w[i],) + w[i+1:]) not in quiet
        assert 2*len(quiet) <= 1 << len(axes)
    return dict(dimension=1 << n, axes=axes, incompatible_pairs=len(gram),
                sign_patterns=1 << len(axes), silent_single_patterns=len(quiet),
                squared_pair_coefficients=sorted(gram.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    inputs = [(5, list(range(1, 8))), (5, sorted(cycles(0))), (4, [1, 10]),
              (5, [1, 2, 9, 10]), (6, [3, 8, 12, 16, 33, 40, 49, 60]),
              (7, [8, 15, 16, 20, 27, 36, 64, 71, 87])]
    rng = Random(383)
    print(json.dumps([check(n, xs, rng) for n, xs in inputs], indent=2, sort_keys=True))
