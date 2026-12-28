"""Exact certificate for Theorem D (CLOSE.md): S_L with L = 17/10 is c-competitive. Conditions (M1), (M2), (F), (T) of Lemma D2 as polynomials in (D,t), r or x = tD,
0 <= D <= L, 0 <= t <= 1, shown >= 0 by Bernstein coefficients with subdivision (cert from check_upper.py), all arithmetic in Fractions."""
from fractions import Fraction as Q
from math import factorial
import json, os, sys
from check_upper import cert, add, mul

def verify(L, c, k, pi, be):
    C = L*(c-1)/2; assert be < 0 < C + be
    box = (Q(0), L, Q(0), Q(1)); one = {(0, 0): Q(1)}
    P = lambda terms: {e: sum(v for f, v in terms if f == e) for e, _ in terms}
    at_r = lambda T: P([((i+j, i), v) for (i, j), v in T.items()])        # r^i D^j with r = tD
    at_D = lambda T: P([((i+j, 0), v) for (i, j), v in T.items()])        # r = D
    dr = lambda T: {(i-1, j): i*v for (i, j), v in T.items() if i} or {(0, 0): Q(0)}
    dD = lambda T: {(i, j-1): j*v for (i, j), v in T.items() if j} or {(0, 0): Q(0)}
    I = lambda T: {(i+1, j): v/(i+1) for (i, j), v in T.items()}          # int_0^r
    def avg(T):                                                            # (T(D,D) - T(x,D))/(D-x), x = tD
        return P([((i-1+j, a), v) for (i, j), v in T.items() for a in range(i)] or [((0, 0), Q(0))])
    lo = {(i, 0): Q((-1)**i, factorial(i)) for i in range(12)}            # lower bound of e^{-r}, as polynomial in r
    hiD = {(i, 0): Q((-1)**i, factorial(i)) for i in range(13)}           # upper bound of e^{-D}, as polynomial in D
    poly = lambda co: {(i, 0): Q(v) for i, v in enumerate(co)}; dpi = poly([i*v for i, v in enumerate(pi)][1:]); pi = poly(pi)
    S = lambda *ts: __import__('functools').reduce(lambda a, b: add(a, b[1], b[0]), ts, {(0, 0): Q(0)})
    nuL = {(1, 0): Q(1)}                                                   # L nu = D
    res = {}
    for name, ln in (('nu=0', {(0, 0): Q(0)}), ('nu=D/L', nuL)):
        res['M1 '+name] = cert(S((-1, at_r(dr(k))), (-1, mul(ln, at_r(dD(dr(k)))))), box)
        res['M2 '+name] = cert(S((-1, at_r(dr(k))), (-1, at_r(dr(dr(k)))), (-1, mul(S((1, one), (-1/L, ln)), at_r(dD(dr(k))))), (-2*be/L**2, at_r(lo))), box)
        mean = lambda T: P([((i+j, 0), v/(i+1)) for (i, j), v in T.items()])  # (1/D) int_0^D T dr
        res['F '+name] = cert(S((2, pi), (1, mul(ln, dpi)), (2*(C+be), lo), (-2, one), (-L, at_D(k)), (-L, mean(k)), (-L, mul(ln, mean(dD(k))))), box)
    x = {(1, 1): Q(1)}; Lx = S((L, one), (-1, x)); LD = S((L, one), (-1, nuL))
    W = add(I(k), k); k0 = {(0, 0): Q(0)}; assert all(i > 0 for i, _ in k)   # k(0,D) = 0
    A = S((-1, at_D(k)), (1, at_r(W)), (1, mul(Lx, avg(W))), (-1, pi))
    J = I(dD(k)); B = S((1, at_r(J)), (1, mul(Lx, avg(J))), (-1, dpi))
    Ilo = I(lo); E = S((1, at_r(Ilo)), (-1, mul(x, hiD)), (1, mul(Lx, S((1, avg(Ilo)), (-1, hiD)))))
    res['T'] = cert(S((1, mul(Lx, A)), (1, mul(LD, B)), (-2*be/L**2, mul(Lx, E))), box)
    return res

if __name__ == "__main__":
    f = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "close_cert.json")
    d = json.load(open(f)); L, c, be = Q(d["L"]), Q(d["c"]), Q(d["beta"])
    k = {tuple(map(int, e.split(','))): Q(v) for e, v in d["k"].items()}; pi = [Q(v) for v in d["pi"]]
    r = verify(L, c, k, pi, be); print("L", L, "c", c, "beta", be, "k", d["k"], "pi", d["pi"]); print(r); assert all(r.values())
    assert not all(verify(L, Q(5), k, pi, be).values())      # sanity: the test can fail
    print("certificate ok")
