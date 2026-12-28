"""Theorem V, part 3: K - EC >= 0 for all transitive networks with 5, 6 or 7 states (exact, sympy).

K - EC is computed as a rational function of the rates. For every order of the rates the numerator has only
coefficients >= 0 in the smallest rate and the successive differences; the denominator has coefficients of one sign.
"""
import itertools

from sympy import Poly, QQ, expand, simplify, symbols
from sympy.polys.matrices import DomainMatrix


def cyclic(n):
    return [[(x + y) % n for y in range(n)] for x in range(n)]


def symmetric3():
    p = list(itertools.permutations(range(3)))
    return [[p.index(tuple(x[y[i]] for i in range(3))) for y in p] for x in p]


def difference(mul):
    n = len(mul)
    one = next(g for g in range(n) if mul[g] == list(range(n)))
    inv = [mul[g].index(one) for g in range(n)]
    cls = sorted({tuple(sorted({h, inv[h]})) for h in range(n) if h != one})
    V = symbols("r0:%d" % len(cls))
    F = QQ.frac_field(*V)
    rate = {h: F.from_sympy(V[i]) for i, c in enumerate(cls) for h in c}
    q = lambda x, y: rate[mul[inv[x]][y]]
    shifts = [tuple(mul[g]) for g in range(n)]
    assert all(q(a[x], a[y]) == q(x, y) for a in shifts for x in range(n) for y in range(n) if x != y)
    can = lambda S: min(tuple(sorted(a[x] for x in S)) for a in shifts)
    EC = {can((0,)): F.zero}
    for k in range(2, n + 1):
        orb = sorted({can(S) for S in itertools.combinations(range(n), k)})
        ix = {S: i for i, S in enumerate(orb)}
        N = len(orb)
        M = [[F.zero] * N for _ in orb]
        rhs = [[F.one] for _ in orb]
        for S in orb:
            i = ix[S]
            for x in S:
                rest = [z for z in S if z != x]
                for y in range(n):
                    if y == x:
                        continue
                    r = q(x, y)
                    M[i][i] += r
                    if y in S:
                        rhs[i][0] += r * EC[can(rest)]
                    else:
                        M[i][ix[can(rest + [y])]] -= r
        sol = DomainMatrix(M, (N, N), F).lu_solve(DomainMatrix(rhs, (N, 1), F))
        EC = {S: sol[ix[S], 0].element for S in orb}
    total = sum((q(0, y) for y in range(1, n)), F.zero)
    L = [[total if x == z else -q(x, z) for z in range(1, n)] for x in range(1, n)]
    hit = DomainMatrix(L, (n - 1, n - 1), F).lu_solve(DomainMatrix([[F.one]] * (n - 1), (n - 1, 1), F))
    K = sum((hit[i, 0].element for i in range(n - 1)), F.zero) / n
    diff = K - EC[can(range(n))]
    return V, cls, diff.numer.as_expr(), diff.denom.as_expr()


for name, mul in (("Z_5", cyclic(5)), ("S_3", symmetric3()), ("Z_7", cyclic(7))):
    V, cls, num, den = difference(mul)
    c = Poly(den, *V).coeffs()
    sign = 1 if c[0] > 0 else -1
    assert all(sign * x > 0 for x in c)
    T = symbols("x0:%d" % len(V))
    orders = 0
    for perm in itertools.permutations(range(len(V))):
        sub = {V[p]: sum(T[: i + 1]) for i, p in enumerate(perm)}
        P = Poly(expand(num.subs(sub, simultaneous=True)), *T)
        assert all(sign * x >= 0 for x in P.coeffs())
        orders += 1
    if name == "Z_5":
        r, s = V
        f = r*s*(r-s)**2 / (15*(r+s)*(r**2+3*r*s+s**2)*(5*r**2+11*r*s+5*s**2))
        assert simplify(num/den - f) == 0
    print(name, "K - EC >= 0 for all rates,", orders, "orders", flush=True)
