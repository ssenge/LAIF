"""Exact number of causal regions of one layer of time-to-first-spike neurons, by linear programs (README.md).

Neuron r has the weights u[r] > 0 and the threshold 1. For spike times t it fires at the T with sum_i u[r,i] (T - t_i)_+ = 1,
and its causal set is {i : t_i < T}. A tuple of sets is counted if its region has inner points."""
from itertools import permutations, product
from math import comb, factorial
import numpy as np
from scipy.optimize import linprog


def feasible(rows, k, positive):
    """Is there an x in R^k with a.x < b for all (a, b) in rows (and x > 0)? Maximizes the slack for rows of norm 1."""
    A = np.array([a for a, _ in rows]).reshape(-1, k); b = np.array([b for _, b in rows], float)
    n = np.linalg.norm(A, axis=1); A = np.c_[A / n[:, None], np.ones(len(n))]; b = b / n
    if positive: A = np.vstack([A, np.c_[-np.eye(k), np.ones(k)]]); b = np.r_[b, np.zeros(k)]
    r = linprog(np.r_[np.zeros(k), -1], A, b, bounds=[(None, None)] * k + [(None, 1)], method="highs")
    return r.status == 0 and -r.fun > 1e-9


def by_order(u):
    """For every order of the inputs: a causal set is a prefix of length q iff A_q < 1 < A_{q+1}, linear in the gaps."""
    m, d = u.shape; found = set()
    for p in permutations(range(d)):
        W = np.cumsum(u[:, p], 1)
        def extend(r, rows, sets):
            if r == m: found.add(sets); return
            for q in range(1, d + 1):
                new = list(rows)
                if q > 1: new.append((np.r_[W[r, :q - 1], np.zeros(d - q)], 1))
                if q < d: new.append((-np.r_[W[r, :q], np.zeros(d - 1 - q)], -1))
                if feasible(new, d - 1, True): extend(r + 1, new, sets + (frozenset(p[:q]),))
        extend(0, [], ())
    return found


def by_chain(u):
    """For every chain of causal sets in every order of the neurons: t_i < T_r < t_j, linear in the spike times (t_0 = 0)."""
    m, d = u.shape; found = set()
    for level in product(range(m + 1), repeat=d):
        if 0 not in level: continue
        for s in permutations(range(m)):
            sets = [None] * m
            for a, r in enumerate(s): sets[r] = frozenset(i for i in range(d) if level[i] <= a)
            if tuple(sets) in found: continue
            rows = []
            for r in range(m):
                S = sorted(sets[r]); W = u[r, S].sum(); c = np.zeros(d); c[S] = u[r, S] / W   # T_r = 1/W + c.t
                for i in range(d):
                    e = np.eye(d)[i]
                    if d > 1 and np.abs(e - c).max() > 1e-12: rows.append(((e - c)[1:], 1 / W) if i in sets[r] else ((c - e)[1:], -1 / W))
            if feasible(rows, d - 1, False): found.add(tuple(sets))
    return found


def vertices(v):
    """Assignments of the m = d - 1 neurons to inputs for which the system in the proof of Theorem 2 has a solution y > 0."""
    m, d = v.shape; n = 0
    for js in product(range(d), repeat=m):
        I = [i for i in range(d) if i not in js]; M = [np.ones(len(I))]
        for j in set(js):
            R = [r for r in range(m) if js[r] == j]; M += [v[r, I] - v[R[0], I] for r in R[1:]]
        n += (np.linalg.solve(np.array(M), np.eye(len(I))[0]) > 0).all()
    return n


if __name__ == "__main__":
    rng = np.random.default_rng(0)
    for d, m in [(2, 3), (3, 2), (3, 3), (4, 2)]:
        for _ in range(3):
            u = np.exp(rng.normal(size=(m, d))); assert by_order(u) == by_chain(u)
    print("both methods agree")
    for m in range(1, 9):                                   # Theorem 3: d = 3
        u = np.exp(np.c_[np.arange(m), -np.arange(m), np.zeros(m)] * .3 + .05 * rng.normal(size=(m, 3)))
        c = len(by_order(u)); print("d=3 m=%d: %d" % (m, c)); assert c == 4 * m * m + 2 * m + 1
        if m <= 5: assert len(by_chain(u)) == c
        assert all(len(by_order(np.exp(rng.normal(size=(m, 3))))) <= c for _ in range(3))
    for m, D in [(2, 8), (3, 5)]:                           # Theorem 1: m fixed, weights 1 and 1 + m in turns
        for d in range(2, D + 1):
            u = 1 + m * (np.arange(d) % m == np.arange(m)[:, None]) + .01 * rng.random((m, d))
            c = len(by_chain(u)); top = factorial(m) * ((m + 1) ** d - m ** d); assert c <= top
            print("m=%d d=%d: %d regions, shared weights %d, upper bound %d, ratio to m!(m+1)^d %.3f" % (m, d, c, top // factorial(m), top, c / factorial(m) / (m + 1) ** d), flush=True)
    # Theorem 2, d = 4, m = 3: mean number of crossing points of the limit system, 3! * a_4 = 43
    x = [vertices(rng.uniform(-1, 1, (3, 4))) for _ in range(4000)]
    print("crossing points: mean %.2f, standard error %.2f (43 expected)" % (np.mean(x), np.std(x) / 4000 ** .5)); assert abs(np.mean(x) - 43) < .4
    for _ in range(5):                                      # each crossing point belongs to its own region
        v = rng.uniform(-1, 1, (3, 4)); assert len(by_order(1 + 1e-3 * v)) >= vertices(v)
