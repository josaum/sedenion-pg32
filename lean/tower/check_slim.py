"""All 29^4 two-label masks in 32D. Recompute via matching and independent sets."""

import itertools
import json
from collections import Counter
from functools import cache


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def adjacent(i, j):
    # Q_2 square K_7. Coordinates 0, 8, 16, 24 do not participate.
    return (i != j and (i >> 3) == (j >> 3)) or (i ^ j) in (8, 16)


adj = [sum(1 << j for j in range(32) if j % 8 and adjacent(i, j)) for i in range(32)]


@cache
def solve(mask):
    if not mask:
        return 0, 0
    x = mask & -mask
    others = mask ^ x
    nbr = others & adj[x.bit_length() - 1]
    t, a = solve(others)
    # x can be alone or paired with a neighbor. There is no triangle.
    for y in bits(nbr):
        t = min(t, solve(others ^ (1 << y))[0])
    return 1 + t, max(a, 1 + solve(others ^ nbr)[1])


def ring(mask):
    if mask.bit_count() != 7 or any((mask & adj[i]).bit_count() != 2 for i in bits(mask)):
        return False
    reached = mask & -mask
    while True:
        prev = reached
        for i in bits(prev):
            reached |= mask & adj[i]
        if reached == prev:
            return reached == mask


def contains_ring(mask):
    if mask.bit_count() < 7:
        return False
    if mask.bit_count() == 7:
        return ring(mask)
    return any(ring(mask ^ (1 << i)) for i in bits(mask))


def verify():
    pairs = list(itertools.combinations(range(7), 2))
    masks = (3, 14, 22, 25, 29, 37, 42, 45, 49, 54, 58)
    counts = [sum(((m >> i) ^ (m >> j)) & 1 for m in masks) for i, j in pairs]
    assert counts == [10] + [6]*20
    choices = [i << 1 for i in range(128) if i.bit_count() <= 2]
    tally = Counter()
    matches = cycles = 0
    best = (0, 1)
    for a, b, c, d in itertools.product(choices, repeat=4):
        mask = a | (b << 8) | (c << 16) | (d << 24)
        n, m = solve(mask)
        r = int(contains_ring(mask))  # At most 8 vertices, so at most one copy.
        assert 3*n <= 4*m and 3*r <= m and 10*n <= 13*m+r
        assert (3*n == 4*m) == (not mask or (m == 3 and r == 1))
        cycles += r
        matches += bool(mask and 3*n == 4*m)
        if not r and n*best[1] > m*best[0]:
            best = n, m
        tally[f"{n},{m}"] += 1
    assert sum(tally.values()) == 29**4
    return dict(dimension=32, incl_empty=sum(tally.values()), by_theta_alpha=dict(tally),
                nonempty_equality=matches, with_induced_C7=cycles, best_without_C7=list(best),
                cut_separations=counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    print(json.dumps(verify(), indent=2, sort_keys=True))
