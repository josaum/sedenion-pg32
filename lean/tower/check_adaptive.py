"""Compare Lean's computed plans with subset DP on the direct right sign test.

The DP is a test oracle for small induced graphs. It never uses the row
colouring, the parity obstruction or a packing as a substitute for a cover.
"""
from ast import literal_eval
from collections import Counter
from functools import cache
from itertools import combinations
import json
from random import Random
import subprocess

from crosscheck import sign
from check_iq import act, add_signal, distance, measure, sq, transmit


def right(n, i, j):
    assert i != j
    return all(sign(n, x, i) * sign(n, x ^ i ^ j, j) ==
               -sign(n, x, j) * sign(n, x ^ i ^ j, i)
               for x in range(1 << n))


def cycles(r):
    return [32 * t + 3 * (t.bit_count() % 2) + i for t in range(1 << r)
            for i in (1, 2, 10, 26, 27, 19, 17)]


def graph_checks():
    product = {}
    for n in range(3, 9):
        tail = [i for i in range(1 << n) if i % 8]
        edges = 0
        for i, j in combinations(tail, 2):
            a, u = divmod(i, 8)
            b, v = divmod(j, 8)
            edge = right(n, i, j)
            assert edge == (a == b or (u == v and (a ^ b).bit_count() == 1))
            edges += edge
        product[str(1 << n)] = dict(vertices=len(tail), edges=edges)
    lifts = {}
    for r in range(5):
        xs = cycles(r)
        assert len(xs) == len(set(xs)) == 7 << r
        for i, j in combinations(range(len(xs)), 2):
            edge = right(5 + r, xs[i], xs[j])
            assert edge == (i // 7 == j // 7 and j - i in (1, 6))
        lifts[str(32 << r)] = dict(axes=len(xs), components=1 << r)
    return product, lifts


class Oracle:
    def __init__(self, n, xs):
        self.n, self.xs = n, xs
        self.neighbors = [0] * len(xs)
        for i, j in combinations(range(len(xs)), 2):
            if right(n, xs[i], xs[j]):
                self.neighbors[i] |= 1 << j
                self.neighbors[j] |= 1 << i

    @cache
    def clique(self, mask):
        if not mask:
            return True
        i = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << i)
        return rest & ~self.neighbors[i] == 0 and self.clique(rest)

    @cache
    def solve(self, mask):
        if mask == 0:
            return 0, 0
        i = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << i)
        adjacent = rest & self.neighbors[i]
        cover, pack = self.solve(rest)
        pack = max(pack, 1 + self.solve(rest ^ adjacent)[1])
        # An overlapping cover can be made disjoint by deleting repeated
        # memberships. Minimize over all cliques containing the first vertex.
        sub = adjacent
        while sub:
            if self.clique(sub):
                cover = min(cover, self.solve(rest ^ sub)[0])
            sub = (sub - 1) & adjacent
        return cover + 1, pack

    def census(self):
        n = 1 << len(self.xs)
        hist = Counter(self.solve(i) for i in range(n))
        assert all(c >= p for (c, p) in hist)
        return dict(dimension=1 << self.n, domain=len(self.xs), subsets=n,
                    strict_gaps=sum(v for (c, p), v in hist.items() if c > p),
                    full=self.solve(n - 1))


def check_iq(n, assignment, count, rng):
    # Give the multiplier a scalar even in the zero-imaginary case.
    d = 1 << n
    q = [3] + [0] * (d - 1)
    for i in assignment:
        q[i] = rng.choice([-3, -2, 1, 4])
    def signal():
        return tuple([rng.randint(-2, 2) for _ in range(8)] for _ in range(2))
    B, h, g = [signal() for _ in range(d)], signal(), signal()
    X, Y = measure(h, B), measure(g, B)
    joint = 0
    total = ([0] * d, [0] * d)
    for a in range(d // 8):
        piece = [x if assignment.get(i, 0) == a else 0 for i, x in enumerate(q)]
        if a >= max(1, count):
            assert not any(piece)
            continue
        U = transmit(n, B, piece)
        u, v = measure(h, U), measure(g, U)
        assert u == act(X, piece) and v == act(Y, piece)
        joint += distance(u, v)
        total = add_signal(total, u)
    assert total == act(X, q)
    assert joint == sq(q) * distance(X, Y)
    return joint


def main():
    assert __debug__
    product, lifts = graph_checks()
    space = [Oracle(3, list(range(1, 8))), Oracle(4, list(range(1, 16))),
             Oracle(5, cycles(0)), Oracle(6, cycles(1))]
    census = [oracle.census() for oracle in space]
    assert [r["strict_gaps"] for r in census] == [0, 0, 1, 255]
    assert [r["full"] for r in census] == [(1, 1), (2, 2), (4, 3), (8, 6)]
    expected = [(0, []), (1, []), (1, [1, 9]), (1, [1, 10]),
                (1, space[1].xs), (2, [i for i in cycles(0) if i != 27]),
                (2, cycles(0)), (3, cycles(1))]
    output = subprocess.check_output(["lake", "env", "lean", "Examples.lean"], text=True)
    actual = [literal_eval(line) for line in output.splitlines() if line.strip()]
    rng, checked = Random(20261225), []
    for (u, indices), (count, pairs) in zip(expected, actual, strict=True):
        oracle = space[u]
        assignment = dict(pairs)
        assert sorted(assignment) == sorted(indices) and len(pairs) == len(assignment)
        assert set(assignment.values()) == set(range(count))
        mask = sum(1 << oracle.xs.index(i) for i in indices)
        minimum, packing = oracle.solve(mask)
        assert count == minimum
        groups = [[i for i in indices if assignment[i] == a] for a in range(count)]
        for group in groups:
            assert all(right(oracle.n, i, j) for i, j in combinations(group, 2))
        joint = check_iq(oracle.n, assignment, count, rng)
        checked.append(dict(dimension=1 << oracle.n, groups=groups, minimum=count,
                            packing=packing, iq_distance=joint))
    print(json.dumps(dict(graph=product, induced_cycles=lifts, dynamic_program=census,
                          lean_plans=checked, hardware=False), indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
