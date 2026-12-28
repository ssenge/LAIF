"""Exact checks of the identities behind PROOF.md section 6 (c = 2 lower bound).
Element type: p-sources x_j, q-sources y_j, background b, b'. Generating function g(x) = 1 + 2xs + x^2 r per p-source (s = u-1, r = v-2u+1;
u, v mark a single / double hit), same with s', r' (S, R) for q; background factor exp(b z + b' z'). Null type: sum x + b = sum y + b'.
Claim "P is null" = P lies in the linear span of generating functions of null types (or of their Taylor coefficients in b)."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as cwr
P0 = 2**61 - 1
V = 6                                                       # exponents of (s, r, S, R, z, Z)
def mul(A, B, zmax=2):
    o = {}
    for a, x in A.items():
        for b, y in B.items():
            k = tuple(i+j for i, j in zip(a, b))
            if k[4]+k[5] <= zmax: o[k] = o.get(k, 0) + x*y
    return {k: v for k, v in o.items() if v}
def add(*T):
    o = {}
    for c, A in T:
        for k, v in A.items(): o[k] = o.get(k, 0) + Q(c)*v
    return {k: v for k, v in o.items() if v}
def var(i): return {tuple(int(j == i) for j in range(V)): Q(1)}
one = {(0,)*V: Q(1)}; s, r, S, R, z, Z = map(var, range(V))
g = lambda x: add((1, one), (2*x, s), (x*x, r)); G = lambda x: add((1, one), (2*x, S), (x*x, R))
def typ(xs, ys):
    o = one
    for x in xs: o = mul(o, g(x))
    for y in ys: o = mul(o, G(y))
    return o
def prod(*F):
    o = one
    for f in F: o = mul(o, f)
    return o
def rank_test(basis, targets):
    """True for each target in the span of basis; Gaussian elimination modulo a 61-bit prime (values have denominators 4^k)."""
    md = lambda A: {k: v.numerator % P0 * pow(v.denominator, -1, P0) % P0 for k, v in A.items()}
    piv = {}
    def red(A):
        A = dict(A)
        for k in sorted(set(A) | set(piv)):
            c = A.get(k, 0) % P0
            if c and k in piv:
                for kk, v in piv[k].items(): A[kk] = (A.get(kk, 0) - c*v) % P0
        return {k: v for k, v in A.items() if v % P0}
    for A in basis:
        A = red(md(A))
        while A:
            k = min(A); c = pow(A[k], -1, P0); piv[k] = {kk: v*c % P0 for kk, v in A.items()}; break
    return [not red(red(md(t))) for t in targets]
grid = [Q(i, 4) for i in range(5)]
ms = [xs for xs in cwr(grid, 3)]
null3 = [typ(xs, ys) for xs in ms for ys in ms if sum(xs) == sum(ys)]
sg, SG = add((1, g(1)), (-1, one)), add((1, G(1)), (-1, one)); sS = mul(sg, SG)
h = Q(1, 2)
def lift(b, combo):                                         # -sigma sigma' (Phi_b - 1) - 2 s sum kappa Phi_{b_j}
    return add((-1, mul(sS, add((1, typ(*b)), (-1, one)))), *[(-2*k, mul(s, typ(*t))) for k, t in combo])
T1 = lift(((1,), (1,)), [(-4, ((1,), (h, h))), (4, ((h, h), (1,)))])
T2 = lift(((h,), (h,)), [(-8, ((h,), (Q(1, 4),)*2)), (8, ((Q(1, 4),)*2, (h,)))])
T3 = add((2, s), (2, S)); T4 = add((1, r), (1, R), (1, sS)); T5 = add((1, r), (-1, R), (-4, mul(s, add((1, s), (1, S)))))
wrong = [mul(sS, one), T3 and add((2, s)), lift(((1,), (1,)), [(4, ((1,), (h, h))), (-4, ((h, h), (1,)))]), add((1, r), (1, R), (-1, sS))]
# a grid of quarters has too few distinct source values for 4s^2 - 2r (degree 8 in x), so T5 needs a finer grid
fine = [Q(i, 16) for i in range(17)]
m2 = list(cwr(fine, 2)); null2 = [typ(xs, ys) for xs in m2 for ys in m2 if sum(xs) == sum(ys)]
T6 = add((4, mul(s, s)), (-2, r))
print("finer grid, 4s^2 - 2r and T5:", rank_test(null2, [T6, T5]), " controls rejected:", [not t for t in rank_test(null2, [add((4, mul(s, s)), (2, r)), r, mul(s, s), sS])])
print("null-span membership:", rank_test(null3, [T1, T2, T3, T4]), " wrong signs rejected:", [not t for t in rank_test(null3, wrong)])
# Lemma 6.1: -sigma sigma'(Phi_b - 1) lies in span{null} + 2s span{null - 1}; without the "- 1" it does not
g3 = [Q(i, 6) for i in range(7)]; m3 = list(cwr(g3, 3))
m4 = list(cwr(g3, 4)); nulls = [typ(xs, ys) for xs in m4 for ys in m4 if sum(xs) == sum(ys)]
space = list(nulls)
bs = [((h,), (h,)), ((1,), (1,)), ((Q(1, 3),), (Q(1, 3),)), ((1,), (h, h)), ((Q(1, 3), Q(2, 3)), (1,)), ((1, h), (1, h))]
space += [mul(s, add((1, typ(xs, ys)), (-1, one))) for xs in m3 for ys in m3 if sum(xs) == sum(ys)]
print("Lemma 6.1:", rank_test(space, [mul(sS, add((1, typ(*b)), (-1, one))) for b in bs]), " controls rejected:", [not t for t in rank_test(space, [sS, s, mul(s, S), r])])
# identity (L): (z-z')^2 + 4 sigma sigma' - 8 s (z + 2s' - z' - 2s) is null, with Taylor coefficients in the background mass
def coef(xs, ys, side, j):                                  # coefficient of b^j in exp(b z) g'(b) * null type (side 0), or mirrored
    a, B1, B2 = (z, S, R) if side == 0 else (Z, s, r)
    c = {1: add((1, a), (2, B1)), 2: add((h, mul(a, a)), (2, mul(a, B1)), (1, B2))}[j]
    return mul(c, typ(xs, ys))
ext = null3 + [coef(xs, ys, sd, j) for xs in cwr(grid, 1) for ys in cwr(grid, 1) if sum(xs) == sum(ys) for sd in (0, 1) for j in (1, 2)]
ext += [mul(add((1, z), (1, Z)), add((1, z), (1, Z)))]
zz = add((1, z), (-1, Z)); inner = add((1, z), (2, S), (-1, Z), (-2, s))
L = add((1, mul(zz, zz)), (4, sS), (-8, mul(s, inner)))
print("(L):", rank_test(ext, [L]), " without the correction rejected:", [not t for t in rank_test(ext, [add((1, mul(zz, zz)), (4, sS)), mul(zz, zz)])])
# (I2): -2s x = g'(x) - 1 - x(2s+2s') - x^2 r' and 2 s x = g(x) - 1 - x^2 r
for x in (h, Q(1, 7)):
    assert add((2*x, s), (-1, g(x)), (1, one), (x*x, r)) == {} and add((-2*x, s), (-1, G(x)), (1, one), (2*x, s), (2*x, S), (x*x, R)) == {}
# Poisson smoothness: sum ((u-1)^j Poi(l))^2 / Poi(l) = j!/l^j
import math
for l in (2.0, 9.0):
    p = [math.exp(-l + n*math.log(l) - math.lgamma(n+1)) for n in range(120)]
    for j in (1, 2, 3):
        d = p[:]
        for _ in range(j): d = [(d[n-1] if n else 0) - d[n] for n in range(120)]
        assert abs(sum(a*a/b for a, b in zip(d, p))*l**j/math.factorial(j) - 1) < 1e-6
print("done")
