"""The constant c(sigma) of CLUSTER.md for the cycle with b equal rates, 3 <= b <= 20, in exact fractions.

usage: cycle_constant.py [largest b]

F(J) is the mean of the integral of j(b-2j)/b, j = |J_t|, for the cluster J_t of the cycle until absorption.
Only sets J that are arcs, or two arcs, occur in formula (4).
"""
import sys
from fractions import Fraction as Fr


def solve(rows, rhs):
    """Gaussian elimination for sparse rows {column: value}."""
    n = len(rows)
    rows = [dict(r) for r in rows]
    rhs = list(rhs)
    for i in range(n):
        piv = rows[i][i]                       # nonzero: the matrix is weakly diagonally dominant with absorption
        for k in range(i + 1, n):
            f = rows[k].pop(i, None)
            if f:
                f = f / piv
                for c, v in rows[i].items():
                    if c > i:
                        rows[k][c] = rows[k].get(c, 0) - f * v
                rhs[k] -= f * rhs[i]
    x = [Fr(0)] * n
    for i in reversed(range(n)):
        x[i] = (rhs[i] - sum(v * x[c] for c, v in rows[i].items() if c > i)) / rows[i][i]
    return x


def canonical(J, b):
    """Smallest bit mask among the rotations of the set J (bit mask)."""
    full = (1 << b) - 1
    return min(((J << s) | (J >> (b - s))) & full for s in range(b))


def flips(J, b):
    """Changes of the cluster: (new set, rate)."""
    for u in range(b):
        inside = J >> u & 1
        rate = sum((J >> (v % b) & 1) != inside for v in (u - 1, u + 1))
        if rate:
            yield u, J ^ (1 << u), rate


def constant(b):
    full = (1 << b) - 1
    arc = lambda j: (1 << j) - 1
    # all sets reachable from two arcs
    states, stack = {}, []

    def add(J):
        J = canonical(J, b)
        if J not in (0, full) and J not in states:
            states[J] = len(states)
            stack.append(J)

    for j in range(1, b):
        add(arc(j))
        for u in range(b):
            add(arc(j) | 1 << u)
            add(arc(j) & ~(1 << u))
    while stack:
        for _, J2, _ in flips(stack.pop(), b):
            add(J2)
    order = sorted(states)
    index = {J: i for i, J in enumerate(order)}
    rows, rhs = [], []
    for J in order:
        k = bin(J).count("1")
        row, total = {}, Fr(0)
        for _, J2, rate in flips(J, b):
            total += rate
            J2 = canonical(J2, b)
            if J2 in index:
                row[index[J2]] = row.get(index[J2], Fr(0)) - rate
        row[index[J]] = row.get(index[J], Fr(0)) + total
        rows.append(row)
        rhs.append(Fr(k * (b - 2 * k), b))
    sol = solve(rows, rhs)
    F = lambda J: Fr(0) if J in (0, full) else sol[index[canonical(J, b)]]
    assert F(1) == 0                            # EC = K for the cycle

    def S(u, J):
        J &= ~(1 << u)
        total = Fr(0)
        for v in ((u - 1) % b, (u + 1) % b):
            J1 = J & ~(1 << v)
            total += F(J1 | 1 << u | 1 << v) - F(J1 | 1 << u) - F(J1 | 1 << v) + F(J1)
        return total

    # started from one state the cluster is an arc; the mean time at length j is (b-j)/b divided by the cut 2
    integral = sum(Fr(b - j, 2 * b) * sum(rate * S(u, arc(j)) for u, _, rate in flips(arc(j), b))
                   for j in range(1, b))
    return -(S(0, 0) + integral) / 2


if __name__ == "__main__":
    known = {3: Fr(1, 12), 4: Fr(1, 8), 5: Fr(49, 300), 6: Fr(8, 39), 7: Fr(2645, 10556)}
    for b in range(3, (int(sys.argv[1]) if len(sys.argv) > 1 else 20) + 1):
        c = constant(b)
        assert c > 0 and known.get(b, c) == c
        print(b, float(c), flush=True)
