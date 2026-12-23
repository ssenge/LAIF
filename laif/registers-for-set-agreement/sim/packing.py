"""Exhaustive block counts for Theorem 5.
Immediate decisions add 3 each independently.
zero means no clean block or individual decision so far.
last records the kind of five-process block and its B starters.
"""
from functools import lru_cache

memo = lru_cache(None)
seen = set()
N = 12


def counts(n, d):
    if d == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for rest in counts(n - i, d - 1):
                yield (i,) + rest


def drop(row, k):
    out = []
    for x in row:
        y = min(k, x)
        out.append(x - y)
        k -= y
    assert k == 0
    return tuple(out)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def terminal(key, m, t):
    seen.add(key)
    return 5*t - 2*m


@memo
def finish(u, v, b, c, zero, last):
    assert min(u, v, b, c) >= 0 and v <= 1 and b <= 3 and c <= 1
    if u >= 3 and u + b >= 5:
        assert u - 2 - max(0, 2-b) >= 1
        scores = []
        for j in (2, 3):
            fixed = min(b, j)
            need = 5 - fixed
            assert need <= u and b - fixed <= 1
            scores.append(finish(u-need, v, b-fixed, c, zero, ("F", fixed)))
        return min(scores)

    a = u + v
    r = a + b
    assert r <= 6 and (not zero or b <= 2)
    if zero and r == c == 1:
        assert last and b == 0 and a == 1
        kind, d = last
        if kind == "P":
            assert d == 3
        else:
            assert kind == "F" and 0 <= d <= 2
            prep = 3 - d
            assert prep <= 5-d and (5-d-prep+a, d+prep, c) == (3, 3, 1)
        return terminal((kind, u, v, d), 7, 3)

    t = min(2, a, r//2)
    prep = max(0, t-b)
    assert prep <= u and a - prep >= t and min(b, t) + prep == t
    return terminal(("pair", u, v, b, c), r+c, t)


@memo
def pack(row, b, c, stack, zero):
    h, u, v = row
    p = sum(row)
    assert min(row) >= 0 and 0 <= b <= 3 and 0 <= c <= 1
    assert not zero or b <= 2
    if v <= 1:
        last = ("P", 5-sum(stack[-1])) if stack else None
        return 3*h + finish(u, v, b, c, zero and h == 0, last)

    if b < 2 and stack:
        back = stack[-1]
        stack = stack[:-1]
        row = add(row, back)
        b += 5 - sum(back)
        p = sum(row)
        assert p >= 4 and 2 <= b <= 4 and row[2] >= 2

    mixed = b >= 2
    if mixed:
        if p < 4:
            assert 2 <= p <= 3 and b <= 3
            return terminal(("AB", p, b, c), p+b+c, 2)
        reserve = (0, 0, 2)
    else:
        assert not stack
        if u <= 1:
            return 3*h + finish(v, u, c, b, zero and h == 0, None)
        if p < 6:
            assert 4 <= p <= 5
            if zero and p+b+c == 7:
                assert (p-1, b, c) == (4, 1, 1)
                return terminal(("R", p, b, c), 7, 3)
            return terminal(("A", p, b, c), p+b+c, 2)
        reserve = (0, 2, 2)

    pool = sub(row, reserve)
    assert min(pool) >= 0 and sum(pool) >= 2
    scores = []
    for x, y, z in ((2, 1, 1), (1, 2, 1), (1, 1, 2)):
        left = add(drop(pool, x), (0, 0 if mixed else 2-y, 2-z))
        nb = b-y if mixed else b
        assert min(left) >= 0 and 0 <= nb <= 3
        assert sum(left) + nb == p+b-4
        assert not mixed or sum(left) >= 1
        scores.append(pack(left, nb, c, stack, False))
    return 2 + min(scores)


@memo
def provisional(left, right, c, stack, zero):
    if min(sum(left), sum(right)) < 3:
        if sum(left) < sum(right):
            return pack(right, sum(left), c, tuple(y for x, y in stack), zero)
        return pack(left, sum(right), c, tuple(x for x, y in stack), zero)

    scores = []
    for x in (2, 3):
        a = drop(left, x)
        b = drop(right, 5-x)
        block = (sub(left, a), sub(right, b))
        scores.append(provisional(a, b, c, stack + (block,), zero))
    return min(scores)


@memo
def start(rows, zero):
    # Row i is ordered by none, i+1, i+2 modulo three.
    i = min(range(3), key=lambda j: sum(rows[j]))
    c = sum(rows[i])
    if c >= 2:
        scores = []
        for w in range(3):
            rest = tuple(drop(row, 1 + (j == w)) for j, row in enumerate(rows))
            scores.append(start(rest, False))
        return 2 + min(scores)

    left = rows[(i+1) % 3]
    h, v, u = rows[(i+2) % 3]
    return provisional(left, (h, u, v), c, (), zero)


def main():
    worst = 0
    number = 0
    for n in range(N+1):
        for q in counts(n, 9):
            score = start((q[:3], q[3:6], q[6:]), True)
            assert score >= -3, (q, score)
            worst = min(worst, score)
            number += 1

    bits = (0, 1)
    expected = {
        ("pair", u, v, b, c)
        for u in range(5) for v in bits for b in range(4) for c in bits
        if u <= 2 or u+b <= 4
    }
    expected |= {
        ("AB", p, b, c) for p in (2, 3) for b in (2, 3) for c in bits
    }
    expected |= {
        ("A", p, b, c) for p in (4, 5) for b in bits for c in bits
    }
    expected.add(("R", 5, 1, 1))
    expected |= {
        (kind, u, 1-u, d) for u in bits
        for kind, d in (("P", 3), ("F", 2), ("F", 1), ("F", 0))
    }
    assert len(expected) == 85
    assert seen == expected, (expected-seen, seen-expected)
    assert number == 293930 and worst == -3
    print("Vectors", number, "keys", len(seen), "minimum", worst)


if __name__ == "__main__":
    main()
