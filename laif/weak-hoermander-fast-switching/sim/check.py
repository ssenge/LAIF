"""Checks for PROOF.md. Support only, no part of a proof.
(1) Lemma A and the dilation in the free nilpotent algebra; (2) Proposition A for an explicit pair of
fields in R^3 that needs brackets of length 3; (3) the stationary density and (4) the singular term of
Proposition 4. Needs numpy, sympy, mpmath."""
import itertools
import mpmath as mp
import numpy as np
import sympy as sp

rng = np.random.default_rng(1)


# (1) The free Lie algebra sits in the free associative algebra; words longer than r are dropped.
def ad_matrices(n, r):
    words = [w for k in range(1, r + 1) for w in itertools.product(range(n), repeat=k)]
    index = {w: i for i, w in enumerate(words)}
    ads = []
    for a in range(n):
        A = np.zeros((len(words), len(words)))
        for w, j in index.items():
            if len(w) < r:
                A[index[(a,) + w], j] += 1
                A[index[w + (a,)], j] -= 1
        ads.append(A)
    return index, np.array([len(w) for w in words]), ads


def columns(word, s, r, index, ads):
    P, cols = np.eye(len(index)), []
    for a, u in zip(word, s):
        e = np.zeros(len(index))
        e[index[(a,)]] = 1
        cols.append(P @ e)
        E = T = np.eye(len(index))
        for m in range(1, r + 1):
            T = T @ ads[a] * u / m
            E = E + T
        P = P @ E
    return np.array(cols).T


def dim_g(n, r):
    return sum(sum(int(sp.mobius(e)) * n ** (k // e) for e in sp.divisors(k)) // k for k in range(1, r + 1))


for n, r in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 3)]:
    index, deg, ads = ad_matrices(n, r)
    D = dim_g(n, r)
    for length in range(1, r * D + 1):
        word, s = [j % n for j in range(length)], rng.uniform(.5, 1.5, length)
        W = columns(word, s, r, index, ads)
        if np.linalg.matrix_rank(W, tol=1e-9) == D:
            break
    else:
        raise AssertionError("no spanning word found")
    c = .1
    assert np.allclose(columns(word, c * s, r, index, ads), (c ** (deg - 1.))[:, None] * W)
    print(f"(1) n={n} r={r}: dim g = {D}, spanning cyclic word of length {length} <= rD = {r * D}")

# (2) v1 = d/dx, v2 = x^2 d/dy + x d/dz. At x = 0 one bracket is not enough, two are.
X = sp.symbols('x y z')
t = sp.symbols('t1:7', positive=True)
v1, v2 = sp.Matrix([1, 0, 0]), sp.Matrix([0, X[0] ** 2, X[0]])
br = lambda v, w: w.jacobian(X) * v - v.jacobian(X) * w
b12 = br(v1, v2)
at0 = {X[0]: 0}
assert sp.Matrix.hstack(v1, v2, b12).subs(at0).rank() == 2
assert sp.Matrix.hstack(v1, v2, b12, br(v1, b12)).subs(at0).rank() == 3
p = sp.Matrix(X)
for j, u in enumerate(t):
    p = p + u * (v1 if j % 2 == 0 else v2.subs(X[0], p[0]))
J = sp.lambdify((X[0], t), p.jacobian(t), 'numpy')
s = np.array([1., .7, 1.2, .9, .8, 1.1])
for c in (.4, .2, .1, .05):
    low = min(np.linalg.svd(np.array(J(x, c * s), float), compute_uv=False)[-1] for x in np.linspace(-1, 1, 201))
    print(f"(2) c={c}: min over |x|<=1 of the smallest singular value / c^2 = {low / c ** 2:.3f}")
    assert low / c ** 2 > .1

# (3) Three states, y' = a(e_i - y) on the simplex: p_i = y_i prod y_j^(alpha_j - 1) is stationary.
a, y1, y2, *al = sp.symbols('a y1 y2 alpha0:3', positive=True)
y = [1 - y1 - y2, y1, y2]
F = sp.Mul(*[y[j] ** (al[j] - 1) for j in range(3)])
for i in range(3):
    flux = sum(sp.diff(a * (int(i == j) - y[j]) * y[i] * F, y[j]) for j in (1, 2))
    jumps = a * al[i] * F * (1 - y[i]) - a * (sum(al) - al[i]) * y[i] * F
    assert sp.simplify((flux - jumps) / F) == 0
print("(3) stationarity equation holds identically")

# (4) h(x) = int_x^1 (1-y)^alpha0 (y^2-x^2)^(alpha-1) dy, alpha0 = 2: fit the first singular term.
mp.mp.dps = 40


def h(x, alpha):  # y = x + u^2 removes the end-point singularity
    return mp.quad(lambda u: 2 * u ** (2 * alpha - 1) * (2 * x + u * u) ** (alpha - 1) * (1 - x - u * u) ** 2,
                   [0, mp.sqrt(x), mp.sqrt(1 - x)])


def fit(alpha, basis):
    xs = [mp.mpf(j) / 200 for j in range(1, len(basis) + 1)]
    M = mp.matrix(len(xs), len(xs))
    for i, x in enumerate(xs):
        for j, f in enumerate(basis):
            M[i, j] = f(x)
    return mp.lu_solve(M, mp.matrix([h(x, alpha) for x in xs]))[0]


power = lambda e: lambda x: x ** e
K0 = lambda al: mp.gamma(al) * mp.gamma(mp.mpf(1) / 2 - al) / (2 * mp.sqrt(mp.pi))
even = [power(2 * j) for j in range(7)]
cases = [
    ("0.9", mp.mpf(9) / 10, [power(mp.mpf(4) / 5), power(mp.mpf(14) / 5)] + even, K0(mp.mpf(9) / 10)),
    ("2", mp.mpf(2), [power(3), power(5)] + even[:4], K0(mp.mpf(2))),
    ("3/2", mp.mpf(3) / 2, [lambda x: x ** 2 * mp.log(1 / x), lambda x: x ** 4 * mp.log(1 / x), power(3)] + even,
     -mp.mpf(1) / 2),
]
for name, alpha, basis, predicted in cases:
    got = fit(alpha, basis)
    print(f"(4) alpha={name}: fitted {mp.nstr(got, 10)}, formula {mp.nstr(predicted, 10)}")
    assert abs(got - predicted) < mp.mpf(10) ** -7
print("all checks passed")
