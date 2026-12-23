"""Example of explosion-symmetric.md, Theorem 4. Exact: the only Nash point of M is (0,0,0,1/2,1/2), value 1.
Floating point: a start near the cycle of species 1, 2, 3 stays bounded, a start near species 4, 5 explodes."""
from fractions import Fraction as F
from itertools import combinations
import numpy as np
h = F(3, 2)
M = [[-1, -5, 0, -1, -1], [0, -1, -5, -1, -1], [-5, 0, -1, -1, -1], [-h, -h, -h, -1, 3], [-h, -h, -h, 3, -1]]
M = [[F(v) for v in r] for r in M]


def solve(A, b):
    """Gauss-Jordan over the rationals; None if A is singular."""
    n = len(A); A = [r[:] + [c] for r, c in zip(A, b)]
    for i in range(n):
        k = next((k for k in range(i, n) if A[k][i] != 0), None)
        if k is None: return None
        A[i], A[k] = A[k], A[i]; A[i] = [v / A[i][i] for v in A[i]]
        for k in range(n):
            if k != i: A[k] = [u - A[k][i] * v for u, v in zip(A[k], A[i])]
    return [r[-1] for r in A]


found = []
for m in range(1, 6):
    for J in combinations(range(5), m):   # unknowns p_J and the value; equal payoffs on J, sum 1
        z = solve([[M[i][j] for j in J] + [F(-1)] for i in J] + [[F(1)] * m + [F(0)]], [F(0)] * m + [F(1)])
        assert z is not None              # no degenerate support
        p = [F(0)] * 5
        for j, v in zip(J, z): p[j] = v
        if all(v > 0 for v in z[:-1]) and all(sum(a * b for a, b in zip(r, p)) <= z[-1] for r in M):
            found.append((p, z[-1]))
assert found == [([0, 0, 0, F(1, 2), F(1, 2)], 1)]
print("exact: one Nash point (0,0,0,1/2,1/2), value 1")

A = np.array(M, float)


def run(x, T=60.0, dt=1e-3):
    """Fourth order Runge-Kutta for log x; returns the largest total abundance and whether it passed 1e6."""
    l = np.log(np.array(x, float)); f = lambda l: 1 + A @ np.exp(l); top = 0.0
    for _ in range(int(T / dt)):
        a = f(l); b = f(l + dt / 2 * a); c = f(l + dt / 2 * b); d = f(l + dt * c)
        l = l + dt / 6 * (a + 2 * b + 2 * c + d); top = max(top, np.exp(l).sum())
        if top > 1e6: return top, True
    return top, False


s, e = run([.9, .05, .001, 1e-4, 1e-4]); assert not e and s < 2; print("start near the cycle: total abundance <= %.2f up to t = 60" % s)
s, e = run([.01, .01, .01, .5, .5]); assert e; print("start near species 4, 5: passes 1e6")
