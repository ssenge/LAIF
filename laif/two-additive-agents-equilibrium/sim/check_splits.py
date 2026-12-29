"""Eight goods, two additive agents, budgets r and 1: no competitive equilibrium for 2 <= r <= 17/8.

A division gives S to agent 1 and T, the complement of S, to agent 2. Prices p >= 0 and a ratio r
form an equilibrium with it if and only if
    p(S) <= r,   p(T) <= 1,
    p(X) > r  for every bundle X with v1(X) > v1(S),
    p(Y) > 1  for every bundle Y with v2(Y) > v2(T).
With 2 <= r <= 17/8 this is a system of linear inequalities a.z <= b or a.z < b in z = (p, r).
For each of the 256 divisions the program finds rational multipliers >= 0, with sum 1 over the strict
inequalities, such that the weighted sum of the left sides is identically 0 and the weighted sum of
the right sides is <= 0. A solution z would give 0 < 0. Floating point only suggests which
multipliers are nonzero; they are solved for and checked in rational arithmetic.
Two equilibria, at ratios just outside the interval, are checked from the definition.
Requires scipy.
"""
from fractions import Fraction as F

from scipy.optimize import linprog

V1 = (24, 24, 27, 18, 18, 15, 14, 50)  # a1, a2, b, c1, c2, d, x, f
V2 = (24, 24, 27, 18, 18, 15, 14, 64)
N, ALL = 8, 255
LOW, HIGH = F(2), F(17, 8)


def total(w, bundle):
    return sum(w[g] for g in range(N) if bundle >> g & 1)


W1 = [total(V1, X) for X in range(ALL + 1)]
W2 = [total(V2, X) for X in range(ALL + 1)]


def system(S):
    """Rows (a, b, strict) for a.z <= b or a.z < b, where z = (p, r)."""
    T = ALL ^ S

    def row(bundle, sign, r):
        return [sign * (bundle >> g & 1) for g in range(N)] + [r]

    rows = [(row(S, 1, -1), F(0), False), (row(T, 1, 0), F(1), False)]
    rows += [(row(1 << g, -1, 0), F(0), False) for g in range(N)]
    rows += [(row(0, 1, -1), -LOW, False), (row(0, 1, 1), HIGH, False)]
    rows += [(row(X, -1, 1), F(0), True) for X in range(ALL + 1) if W1[X] > W1[S]]
    rows += [(row(Y, -1, 0), F(-1), True) for Y in range(ALL + 1) if W2[Y] > W2[T]]
    return rows


def solve(matrix, rhs):
    """The unique solution of a linear system with independent columns, in rational arithmetic."""
    m = [[F(t) for t in line] + [F(c)] for line, c in zip(matrix, rhs)]
    n = len(matrix[0])
    for j in range(n):
        k = next((i for i in range(j, len(m)) if m[i][j] != 0), None)
        assert k is not None, "dependent columns"
        m[j], m[k] = m[k], m[j]
        m[j] = [t / m[j][j] for t in m[j]]
        for i in range(len(m)):
            if i != j and m[i][j] != 0:
                m[i] = [s - m[i][j] * t for s, t in zip(m[i], m[j])]
    return [m[j][n] for j in range(n)]


def refute(S):
    """Find multipliers for the division S and check them; return the weighted right side."""
    rows = system(S)
    equations = [[a[j] for a, _, _ in rows] for j in range(N + 1)] + [[int(s) for _, _, s in rows]]
    rhs = [0] * (N + 1) + [1]
    guess = linprog([float(b) for _, b, _ in rows], A_eq=equations, b_eq=rhs, method="highs-ds")
    assert guess.status == 0, (S, guess.message)
    used = [i for i, t in enumerate(guess.x) if t > 1e-9]
    weights = solve([[line[i] for i in used] for line in equations], rhs)

    assert all(type(t) is F and t >= 0 for t in weights)
    for j in range(N + 1):
        assert sum(t * rows[i][0][j] for t, i in zip(weights, used)) == 0
    assert sum(t for t, i in zip(weights, used) if rows[i][2]) == 1
    right = sum(t * rows[i][1] for t, i in zip(weights, used))
    assert right <= 0, (S, right)
    return right


def is_equilibrium(p, r, S):
    """The definition, in rational arithmetic."""
    T = ALL ^ S
    return (min(p) >= 0 and total(p, S) <= r and total(p, T) <= 1
            and all(total(p, X) > r for X in range(ALL + 1) if W1[X] > W1[S])
            and all(total(p, Y) > 1 for Y in range(ALL + 1) if W2[Y] > W2[T]))


EXAMPLES = [  # prices, ratio, goods of agent 1
    ([F(199, 800), F(199, 400), F(199, 400), F(199, 800), F(199, 800), F(199, 800),
      F(39, 160), F(121, 160)], F(199, 100), [0, 1, 2, 3, 4, 5]),
    ([F(3189, 8500)] * 3 + [F(1063, 4250)] * 4 + [F(1)], F(1063, 500), [0, 1, 2, 3, 4, 5, 6]),
]


def main():
    for p, r, goods in EXAMPLES:
        S = sum(1 << g for g in goods)
        assert not LOW <= r <= HIGH and is_equilibrium(p, r, S)
        assert not is_equilibrium(p, LOW, S) and not is_equilibrium(p, HIGH, S)
        print(f"equilibrium at r = {r}: S = {goods}, prices {', '.join(map(str, p))}")
    values = [refute(S) for S in range(ALL + 1)]
    assert len(values) == 256
    print(f"weighted right side 0 (strictness is used) for {values.count(0)} divisions, "
          f"negative for {sum(t < 0 for t in values)}")
    print("OK: none of the 256 divisions has equilibrium prices for any r with 2 <= r <= 17/8")


if __name__ == "__main__":
    main()
