"""Exact rational check of the identities (I1), (I2) and of the three-point relations used in PROOF.md.
They are algebraic: they hold for ARBITRARY values f, gx, gy at the grid points once the iterates follow the recursion.
So random rational data in dimension 3 x 2 is used, no convexity needed. All asserts are exact equalities."""
import random
from fractions import Fraction as Q

random.seed(1)
r = lambda: Q(random.randint(-9, 9), random.randint(1, 7))
vec = lambda d: [r() for _ in range(d)]
add = lambda u, v, c=1: [p + c * q for p, q in zip(u, v)]
ip = lambda u, v: sum(p * q for p, q in zip(u, v))
n2 = lambda u: ip(u, u)

for _ in range(300):
    a, b = Q(random.randint(1, 9), 7), Q(random.randint(1, 9), 5)
    I = ['*', 0, 1, 2]
    f = {(i, j): r() for i in I for j in I}
    gx = {k: vec(3) for k in f}
    gy = {k: vec(2) for k in f}
    x, y = {'*': [Q(0)] * 3, 0: vec(3)}, {'*': [Q(0)] * 2, 0: vec(2)}
    for k in (0, 1):
        x[k + 1] = add(x[k], gx[k, k], -a)
        y[k + 1] = add(y[k], gy[k + 1, k], b)
    v = [add(x[k + 1], x[k], -1) for k in (0, 1)]
    u = [add(y[k + 1], y[k], -1) for k in (0, 1)]
    # X(z,w;j) = Bregman distance of f(.,y_j) at x_z with base x_w;  Y(z,w;i) = the same for -f(x_i,.)
    X = lambda z, w, j: f[z, j] - f[w, j] - ip(gx[w, j], add(x[z], x[w], -1))
    Y = lambda z, w, i: -f[i, z] + f[i, w] + ip(gy[i, w], add(y[z], y[w], -1))
    M = lambda k: f[k + 1, k + 1] - f[k, k + 1] - f[k + 1, k] + f[k, k]
    Ex = lambda k: X(k + 1, k, k)
    Ey = lambda k: Y(k + 1, k, k + 1)
    Phi = lambda k: n2(x[k]) / (2 * a) + n2(y[k]) / (2 * b) - f[k, k] / 2
    # (I1)
    assert Phi(1) - Phi(0) == (Ex(0) + Ey(0)) / 2 - X('*', 0, 0) - Y('*', 0, 1) - (f[1, '*'] - f['*', 0])
    # (I2)
    W = lambda k: n2(v[k]) / a + n2(u[k]) / b - M(k) - Ex(k) - Ey(k)
    p = add(gx[1, 0], gx[0, 0], -1)
    c = add(gx[1, 1], gx[1, 0], -1)
    q = add(gy[1, 1], gy[1, 0], -1)
    d = add(gy[2, 1], gy[1, 1], -1)
    rest = X(0, 1, 0) + X(0, 1, 1) + X(2, 1, 0) + Y(0, 1, 1) + Y(0, 1, 2) + Y(2, 1, 1)
    assert W(1) - W(0) == -Ex(0) - Ey(0) - rest + a * ip(p, add(p, c)) + b * ip(q, add(q, d))
    # relations used on the way
    assert ip(p, v[0]) == Ex(0) + X(0, 1, 0) and ip(q, u[0]) == -Ey(0) - Y(0, 1, 1)
    assert add(v[1], v[0], -1) == [-a * t for t in add(p, c)] and add(u[1], u[0], -1) == [b * t for t in add(q, d)]
    M2 = f[2, 1] - f[1, 1] - f[2, 0] + f[1, 0]
    assert ip(c, v[0]) == M(0) + X(0, 1, 1) - X(0, 1, 0) and ip(c, v[1]) == M2 - X(2, 1, 1) + X(2, 1, 0)
    assert ip(d, u[0]) == M2 - Y(0, 1, 2) + Y(0, 1, 1) and ip(d, u[1]) == M(1) + Y(2, 1, 2) - Y(2, 1, 1)
print('identities (I1), (I2) and relations: 300 exact random instances ok')
