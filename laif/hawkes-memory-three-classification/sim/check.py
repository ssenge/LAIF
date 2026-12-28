"""Fluid map F(x1,x2,x3) = ((a x1 + b x2 + c x3)_+, x1, x2) and the chain, for c > 0 and a, b of opposite sign.
Usage: python sim/check.py verdict | table | chain | growth a b c
"""
import sys
import numpy as np


def growth(a, b, c, starts=None, n=6000, burn=2000, seed=0):
    """average log growth per step of the fluid map, one value per start"""
    if starts is None:
        starts = np.vstack([np.eye(3), np.random.default_rng(seed).dirichlet(np.ones(3), 27)])
    x, total = starts.T.astype(float), 0.0
    x = x / x.sum(0)
    for k in range(n):
        x = np.array([np.maximum(a * x[0] + b * x[1] + c * x[2], 0), x[0], x[1]])
        s = x.sum(0)
        x = x / s
        if k >= burn:
            total = total + np.log(s)
    return total / (n - burn)


def top_root(a, b, c):
    z = np.roots([1, -a, -b, -c])
    return max(t.real for t in z if abs(t.imag) < 1e-7)


def triples(rng, count):
    while count:
        a, b, c = rng.uniform(.05, 3), rng.uniform(.05, 3), rng.uniform(.05, 3)
        a, b = (a, -b) if rng.random() < .5 else (-a, b)
        yield a, b, c
        count -= 1


def verdict():
    rng, n = np.random.default_rng(3), [0, 0, 0]
    for a, b, c in triples(rng, 300):
        g, r = growth(a, b, c), top_root(a, b, c)
        if a < 0 and a * b + c <= 0:                       # threshold b = 1
            assert abs(g.max() - np.log(b) / 2) < 5e-3
            n[0] += 1
        elif c <= r**3:                                    # Theorem B: growth log r
            if c < .97 * r**3:
                assert abs(g.max() - np.log(r)) < 5e-3
                n[1] += 1
        elif c > 1.03 * r**3:                              # Theorem D: growth above log r, the same for all starts
            assert g.min() > np.log(r) and np.ptp(g) < 5e-3
            n[2] += 1
    print("agree: %d with a < 0, ab + c <= 0; %d in Theorem B; %d in Theorem D" % tuple(n))


def factor(a, b, c):
    """(name, growth factor of one period, period) if (a,b,c) is in a row of the table"""
    if a > 0:
        g = [1, a, a * a + b]
        while g[-1] > 0 and len(g) < 40:
            g.append(a * g[-1] + b * g[-2] + c * g[-3])
        k = len(g) - 1
        if g[k] < 0 and k >= 2 and b * g[k - 1] + c * g[k - 2] < 0:
            return "1^%d 0 0" % k, c * g[k - 1], k + 2
    else:
        d = a * b + c
        if d > 0 and a * d + b * b < 0 and a * b * (d + c) + c * d < 0:
            return "0 1 0 1 1", b * (a * b + 2 * c), 5
    return None


def table():
    rng, seen = np.random.default_rng(4), {}
    for a, b, c in triples(rng, 3000):
        f = factor(a, b, c)
        if f and seen.get(f[0], 0) < 25 and (a > 0 or a * b + c > 0):
            s = f[1]**(-1 / f[2])                          # scale to the predicted boundary, then 1 % to each side
            for t in (.99, 1.01):
                u = s * t
                g = growth(u * a, u**2 * b, u**3 * c).max()
                assert (g > 0) == (t > 1) and abs(g - np.log(t)) < 4e-3
            seen[f[0]] = seen.get(f[0], 0) + 1
    print("boundary formulas agree:", seen)


def chain():
    rng = np.random.default_rng(5)
    for a, b, c in ((1., -2., 1.), (2., -3., 1.5), (-2., .5, 1.6), (-1., .5, 1.5), (2., -1.5, 1.)):
        s = np.exp(-growth(a, b, c).max())
        out = []
        for t in (.97, 1.03):
            A, B, C = s * t * a, (s * t)**2 * b, (s * t)**3 * c
            x = np.tile([[300.], [0.], [0.]], 300)
            top = np.zeros(300, bool)
            for _ in range(1500):
                m = np.maximum(A * x[0] + B * x[1] + C * x[2] + 1, 0)
                x = np.array([np.where(top, 0, rng.poisson(np.where(top, 0, m))), x[0], x[1]])
                top |= x.sum(0) > 1e5
            out.append(top.mean())
        print("(a,b,c) ~ (%g,%g,%g), critical point (%.3f, %.3f, %.3f): runs above 1e5: %.2f at 0.97 s*, %.2f at 1.03 s*"
              % (a, b, c, s * a, s**2 * b, s**3 * c, *out))


if __name__ == "__main__":
    if sys.argv[1] == "growth":
        a, b, c = map(float, sys.argv[2:5])
        g = growth(a, b, c).max()
        print("largest growth per step %.5f, critical scaling s* = %.5f" % (g, np.exp(-g)))
    else:
        {"verdict": verdict, "table": table, "chain": chain}[sys.argv[1]]()
