"""Exhaustive block choice for Theorem 5.

Enumerate all nine non-immediate type counts with total at most 12.
Immediate decisions independently add 3 each to 5D - 2n.

Every recursive function returns the minimum contribution to 5D - 2n
over all subsequent winner choices. Five-process blocks contribute zero,
clean blocks contribute 2 and individual decisions contribute 3.

Candidate selection uses a fixed order within each row. The minimum
is taken over every clean winner and every five-process majority side.

The final assertion also requires coverage of all 76 terminal count
combinations permitted by the proof.
"""

from functools import lru_cache

N = 12
memo = lru_cache(maxsize=None)
seen = set()


def counts(n, d):
    """All ordered d-tuples of non-negative integers summing to n."""
    if d == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for rest in counts(n - i, d - 1):
                yield (i,) + rest


def drop(row, k):
    """Consume the first k members in a fixed order of types."""
    out = []
    for x in row:
        y = min(k, x)
        out.append(x - y)
        k -= y
    assert k == 0
    return tuple(out)


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def terminal(key, n, t):
    seen.add(key)
    return 5*t - 2*n


@memo
def finish(u, v, b, c):
    """The individual decisions on A have already been counted."""
    assert min(u, v, b, c) >= 0
    assert v <= 1 and b <= 3 and c <= 1

    if u >= 3 and u + b >= 5:
        # Four fixed writers and an available fifth writer on either side.
        assert u - 2 - max(0, 2-b) >= 1
        scores = []
        for x in (2, 3):                 # writers on A
            y = 5 - x                   # writers on B
            fixed = min(b, y)
            need = x + y - fixed
            assert need <= u and b - fixed <= 1
            scores.append(finish(u - need, v, b - fixed, c))
        return min(scores)

    a = u + v
    t = min(2, a, (a + b)//2)
    prepared = max(0, t - b)

    assert a + b <= 6
    assert prepared <= u
    assert a - prepared >= t
    assert min(b, t) + prepared == t

    return terminal(("pair", u, v, b, c), a + b + c, t)


@memo
def pack(row, b, c, stack):
    """Row is (h,u,v). Stack entries give the A part of each
    provisional block, with the last block at the end.
    """
    h, u, v = row
    p = sum(row)
    assert min(row) >= 0 and 0 <= b <= 3 and 0 <= c <= 1

    if v <= 1:
        return 3*h + finish(u, v, b, c)

    if b < 2 and stack:
        back = stack[-1]
        assert sum(back) in (2, 3)
        row = add(row, back)
        b += 5 - sum(back)
        stack = stack[:-1]
        p = sum(row)
        assert p >= 4 and 2 <= b <= 4
        assert row[2] >= 2

    if b >= 2:
        if p < 4:
            assert 2 <= p <= 3 and b <= 3
            return terminal(("AB", p, b, c), p + b + c, 2)

        # Reserve two A starters for C. The B candidates start on B.
        reserve = (0, 0, 2)
        mixed = True
    else:
        assert not stack

        if u <= 1:
            # Exchange the components and both pairs of counts.
            return 3*h + finish(v, u, c, b)

        if p < 6:
            assert 4 <= p <= 5
            return terminal(("A", p, b, c), p + b + c, 2)

        # Both sets of second-component candidates start on A.
        reserve = (0, 2, 2)
        mixed = False

    # Select the A candidates after reserving the other candidates.
    pool = sub(row, reserve)
    assert min(pool) >= 0 and sum(pool) >= 2

    scores = []
    for w in range(3):
        x, y, z = (1 + (w == i) for i in range(3))
        assert x + y + z == 4

        # Return unused candidates to the pool.
        left = add(drop(pool, x), (0, 0 if mixed else 2-y, 2-z))
        new_b = b-y if mixed else b

        assert min(left) >= 0 and 0 <= new_b <= 3
        assert sum(left) + new_b == p + b - 4
        if mixed:
            assert sum(left) >= 1

        scores.append(pack(left, new_b, c, stack))

    return 2 + min(scores)


@memo
def provisional(left, right, c, stack):
    """Each row is ordered by none, the opposite side, C.
    Keep both parts of every provisional block until A is known.
    """
    if min(sum(left), sum(right)) < 3:
        if sum(left) < sum(right):
            return pack(right, sum(left), c,
                        tuple(y for x, y in stack))
        return pack(left, sum(right), c,
                    tuple(x for x, y in stack))

    scores = []
    for x in (2, 3):
        a = drop(left, x)
        b = drop(right, 5-x)
        block = (sub(left, a), sub(right, b))
        assert sum(block[0]) + sum(block[1]) == 5
        scores.append(provisional(a, b, c, stack + (block,)))

    return min(scores)


@memo
def start(rows):
    """Row i gives counts with first component i and second
    component None, (i+1) mod 3, (i+2) mod 3, in that order.
    """
    c = min(range(3), key=lambda i: sum(rows[i]))

    if sum(rows[c]) >= 2:
        scores = []
        for w in range(3):
            rest = tuple(drop(row, 1 + (i == w))
                         for i, row in enumerate(rows))
            scores.append(start(rest))
        return 2 + min(scores)

    # Reorder the two remaining rows as (none, opposite side, C).
    left = rows[(c+1) % 3]
    h, v, u = rows[(c+2) % 3]
    return provisional(left, (h, u, v), sum(rows[c]), ())


def main():
    worst = 0
    number = 0

    for n in range(N + 1):
        for q in counts(n, 9):
            score = start((q[:3], q[3:6], q[6:]))
            assert score >= -4, (q, score)
            worst = min(worst, score)
            number += 1

    # All terminal count combinations allowed by the inequalities.
    # In a pair remainder u <= 2 or u+b <= 4, hence u <= 4.
    expected = {
        ("pair", u, v, b, c)
        for u in range(5)
        for v in range(2)
        for b in range(4)
        for c in range(2)
        if u <= 2 or u + b <= 4
    }
    expected |= {
        ("AB", p, b, c)
        for p in (2, 3)
        for b in (2, 3)
        for c in (0, 1)
    }
    expected |= {
        ("A", p, b, c)
        for p in (4, 5)
        for b in (0, 1)
        for c in (0, 1)
    }

    assert len(expected) == 76
    assert seen == expected, (expected - seen, seen - expected)
    assert number == 293930
    assert worst == -4

    print("Maximum number of non-immediate processes:", N)
    print("Type count vectors:", number)
    print("Terminal count combinations:", len(seen))
    print("Minimum of 5D - 2n:", worst)


if __name__ == "__main__":
    main()
