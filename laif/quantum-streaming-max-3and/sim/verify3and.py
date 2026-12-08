"""Exact certificate for the Max-3AND snapshot LP (one- and two-endpoint coordinates).

Reads profile_L<L>.json, rounds the bucket edges and the rounding probabilities to rationals with
denominator 1000, solves the LP with margin MARGIN on every constraint, rounds the solution to rationals,
and checks with exact arithmetic:
 (1) H(a1, a2, a3) <= q(a1) q(a2) q(a3) for every label triple (unordered; H and q are symmetric);
 (2) H(a(c)) - rho o(c) + sum lam_lo g_lo(c) + lam_up g_up(c) >= 0 for every record c (unordered);
 (3) lam >= 0;
for the certified rho, which it prints. Also checks the one-endpoint LP stays below 2/9 on the same profile.
"""
import os, sys, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

L = int(sys.argv[1]); MARGIN = 1e-6
prof = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f"profile_L{L}.json")))
E = [F(round(x * 1000), 1000) for x in prof["edges"]]; E[0], E[-1] = F(-1), F(1)
R = [F(round(x * 1000), 1000) for x in prof["r"]]
assert all(E[i] < E[i + 1] for i in range(L)) and all(0 <= x <= 1 for x in R)
labels = [(s, i) for s in (1, -1) for i in range(L)]; nl = len(labels); lid = {a: k for k, a in enumerate(labels)}
pairs = [(x, y) for x in range(nl) for y in range(x, nl)]; pid = {p: k for k, p in enumerate(pairs)}
q = lambda a: R[a[1]] if a[0] == 1 else 1 - R[a[1]]
elems = [(s, i, t) for s in (1, -1) for i in range(L) for t in (0, 1)]
sat = lambda rec: all((s == 1 and t == 1) or (s == -1 and t == 0) for s, _, t in rec)


def build(pairwise):
    nP = len(pairs) if pairwise else 0
    o_u, o_p = 2, 2 + nl; o_lo = o_p + nP; o_up = o_lo + 2 * L; nv = o_up + 2 * L

    def hc(trip, sg):
        d = {1: sg}
        for a in trip: d[o_u + lid[a]] = d.get(o_u + lid[a], 0) + sg
        if pairwise:
            for x, y in itertools.combinations(trip, 2):
                kk = o_p + pid[tuple(sorted((lid[x], lid[y])))]; d[kk] = d.get(kk, 0) + sg
        return d
    rows = []
    for trip in itertools.combinations_with_replacement(labels, 3):
        rows.append((hc(trip, 1.0), q(trip[0]) * q(trip[1]) * q(trip[2]), trip, None))
    for rec in itertools.combinations_with_replacement(elems, 3):
        d = hc([(s, i) for s, i, _ in rec], -1.0)
        if sat(rec): d[0] = d.get(0, 0) + 1.0
        for s, i, t in rec:
            d[o_lo + 2 * i + t] = d.get(o_lo + 2 * i + t, 0) - float(E[i] - s)
            d[o_up + 2 * i + t] = d.get(o_up + 2 * i + t, 0) - float(s - E[i + 1])
        rows.append((d, F(0), None, rec))
    ri, ci, va, b = [], [], [], []
    for n, (d, rhs, _, _) in enumerate(rows):
        for kk, v in d.items():
            if v: ri.append(n); ci.append(kk); va.append(v)
        b.append(float(rhs) - MARGIN)
    A = csr_matrix((va, (ri, ci)), shape=(len(rows), nv))
    c = np.zeros(nv); c[0] = -1
    bounds = [(0, 1)] + [(None, None)] * (o_lo - 1) + [(0, None)] * (4 * L)
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method="highs-ipm")
    assert res.status == 0, res.message
    return res.x, (o_u, o_p, o_lo, o_up, nP)


def certify(x, lay, pairwise):
    o_u, o_p, o_lo, o_up, nP = lay
    X = [F(v).limit_denominator(10 ** 9) for v in x]
    for kk in range(o_lo, len(X)):
        if X[kk] < 0: X[kk] = F(0)

    def H(trip):
        h = X[1] + sum(X[o_u + lid[a]] for a in trip)
        if pairwise:
            h += sum(X[o_p + pid[tuple(sorted((lid[a], lid[b2])))]] for a, b2 in itertools.combinations(trip, 2))
        return h
    for trip in itertools.combinations_with_replacement(labels, 3):
        assert H(trip) <= q(trip[0]) * q(trip[1]) * q(trip[2]), trip
    rho = None
    for rec in itertools.combinations_with_replacement(elems, 3):
        v = H([(s, i) for s, i, _ in rec])
        for s, i, t in rec:
            v += X[o_lo + 2 * i + t] * (E[i] - s) + X[o_up + 2 * i + t] * (s - E[i + 1])
        if sat(rec):
            rho = v if rho is None else min(rho, v)
        else:
            assert v >= 0, rec
    return rho


if __name__ == "__main__":
    for pw in (True, False):
        x, lay = build(pw)
        rho = certify(x, lay, pw)
        print(f"L={L} pairwise={pw}: LP rho={x[0]:.6f}, certified rho={float(rho):.6f}", flush=True)
        if pw: assert rho > F(2, 9) and (L != 20 or rho > F(24165, 100000))
        else: assert rho < F(2, 9)
