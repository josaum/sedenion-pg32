"""Independent sparse Gram, cover and induced-exception checks on signed CD tensors."""
from collections import Counter
import json
from check_adaptive import Oracle, cycles
from crosscheck import sign


def profile(bits, axes):
    d = 1 << bits
    # Gram entries off the diagonal vanish when each column has a unique row.
    cuts = [{}, {}, {}]
    for i in axes:
        for j in range(d):
            k = i ^ j
            value = sign(bits, i, j)
            assert value in (-1, 1)
            for cut, key, row in zip(cuts, ((j, k), (i, k), (i, j)), (i, j, k)):
                assert key not in cut
                cut[key] = row, value
    ranks, diagonal = [], []
    for cut in cuts:
        squares = Counter()
        for row, value in cut.values():
            squares[row] += value * value
        assert len(set(squares.values())) == 1
        ranks.append(len(squares))
        diagonal.append(next(iter(squares.values())))
    assert ranks == [len(axes), d, d] and diagonal == [d, len(axes), len(axes)]
    return dict(ranks=ranks, gram_diagonal=diagonal)


def repeat(xs, r):
    # One parity bit, followed by r extra high bits.
    return [64*t + 32*(t.bit_count() % 2) + x for t in range(1 << r) for x in xs]


def verify():
    easy, hard = list(range(1, 8)), cycles(0)
    result = {}
    for r in range(-1, 4):
        n = 5 if r < 0 else 6+r
        u, v = (easy, hard) if r < 0 else (repeat(easy, r), repeat(hard, r))
        out = profile(n, u)
        assert out == profile(n, v)
        if r <= 1:
            m = 1 << max(0, r)
            full = (1 << len(u))-1
            x, y = Oracle(n, u).solve(full), Oracle(n, v).solve(full)
            assert x == (m, m) and y == (4*m, 3*m)
            out["easy_theta_alpha"], out["cycle_theta_alpha"] = list(x), list(y)
        result[str(1 << n)] = out
    # A good mask with a bad induced submask.
    graph = Oracle(5, hard + [12])
    failures = []
    for mask in range(256):
        c, a = graph.solve(mask)
        if 10*c > 13*a:
            failures.append(mask)
    assert failures == [127] and graph.solve(255) == (4, 4)
    return dict(comparison=result, exceptional_submasks_in_8_point_example=failures)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    print(json.dumps(verify(), indent=2, sort_keys=True))
