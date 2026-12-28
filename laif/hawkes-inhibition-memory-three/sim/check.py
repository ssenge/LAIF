"""Checks for the memory-3 Poisson autoregression X_n ~ Poisson((a X_{n-1} + b X_{n-2} + c X_{n-3} + lam)_+).
Usage: python sim/check.py example | fluid | regions | chain
"""
import sys
import numpy as np

rng = np.random.default_rng(1)


def largest_real_root(a, b, c):
    z = np.roots([1, -a, -b, -c])
    z = z[abs(z.imag) < 1e-9].real
    return z.max()


def growth(a, b, c, steps=3000, starts=12):
    """largest growth rate per step of the map x -> ((a x1 + b x2 + c x3)_+, x1, x2) over sampled starts"""
    x = np.vstack([np.eye(3), rng.random((starts, 3))]).T
    logs = np.zeros(x.shape[1])
    for n in range(steps):
        x = np.vstack([np.maximum(a * x[0] + b * x[1] + c * x[2], 0), x[0], x[1]])
        s = x.sum(0)
        dead = s < 1e-300
        logs += np.where(dead, -1e3, np.log(np.where(dead, 1, s)))
        x = x / np.where(dead, 1, s)
    return logs.max() / steps


def example():
    # b = 1, a = c = -2, lam = 1: critical Poisson branching with immigration until 0 is hit
    a, b, c, lam = -2, 1, -2, 1.0
    print("Disc", a*a*b*b + 4*b**3 - 4*a**3*c - 18*a*b*c - 27*c*c)
    q, s, total, m = 1.0, 0.0, 1.0, 10**6
    for _ in range(1, m):
        s += q
        total += np.exp(-lam * s)
        q = -np.expm1(-q)
    total += m * np.exp(-lam * (s + q))          # tail of a sum of terms K/n^2
    exact = 1 / total
    runs = 50000
    x = np.zeros((3, runs), int)
    alive, back = np.ones(runs, bool), 0
    for _ in range(4000):
        new = rng.poisson(np.maximum(a * x[0] + b * x[1] + c * x[2] + lam, 0))
        x = np.vstack([new, x[0], x[1]])
        hit = x.sum(0) == 0
        back += hit.sum()
        x = x[:, ~hit]
    print("P(no return to 0): exact %.4f, simulated %.4f" % (exact, 1 - back / runs))
    assert abs(exact - (1 - back / runs)) < 0.01


def fluid():
    # c < 0: decay exactly if b < 1 and there is no real root >= 1
    done = 0
    while done < 1500:
        a, b, c = rng.uniform(-4, 4), rng.uniform(-3, 2), -rng.uniform(0, 8)
        r = largest_real_root(a, b, c)
        if abs(b - 1) < .02 or abs(r - 1) < .02:
            continue
        assert (growth(a, b, c, 1500) < 0) == (b < 1 and r < 1), (a, b, c)
        done += 1
    print("c < 0:", done, "triples agree with Theorem 2")


def ergodic(a, b, c):
    p = lambda t: max(t, 0)
    if p(a) + p(b) + p(c) < 1:
        return True
    if a < 0 < b < 1 and a*b + c <= 0:
        return True
    if a > 0 and a*a + b <= 0 and a*b + c <= 0 and a*c < 1:
        return True
    return p(a*a + b) + p(a*b + c) + p(a*c) < 1 and (a <= 0 or p(b) + p(c) < 1)


def transient(a, b, c):
    if b > 1 and a*b + c < 0 or a < 0 and b < 0 and c > 1 or min(a, b) >= 0 and a + b + c > 1:
        return True
    if a > 0 and a*a + b < 0 and a*b + c < 0 and a*c > 1:
        return True
    if a * b < 0:
        z = np.roots([1, -a, -b, -c])
        z = z[np.argsort(-abs(z))]
        if abs(z[0].imag) < 1e-9 and z[0].real > 1 and abs(z[1]) < abs(z[0]) - 1e-9:
            return True
    if a > 0:
        g = [0, 0, 1]
        for _ in range(12):
            nxt = a*g[-1] + b*g[-2] + c*g[-3]
            if nxt <= 0:
                return nxt < 0 and b*g[-1] + c*g[-2] < 0 and c*g[-1] > 1
            g.append(nxt)
    return False


def regions():
    n = [0, 0, 0]
    for _ in range(3000):
        a, b, c = rng.uniform(-3, 3), rng.uniform(-3, 3), rng.uniform(0, 3)
        e, t = ergodic(a, b, c), transient(a, b, c)
        assert not (e and t)
        n[0 if e else 1 if t else 2] += 1
        if e or t:
            w = growth(a, b, c, 1500)
            assert (w < 1e-2) if e else (w > -1e-2), (a, b, c, w)
    print("c > 0: decided ergodic, transient, undecided:", n)


def chain():
    # b = 1, a = 3, c = -15: chance to reach 3000 from (0,100,0) before 0
    for lam in (.1, .25, .5, .75, 1, 2):
        x = np.tile(np.array([[0], [100], [0]]), 500)
        up = down = 0
        for _ in range(60000):
            new = rng.poisson(np.maximum(3 * x[0] + x[1] - 15 * x[2] + lam, 0))
            x = np.vstack([new, x[0], x[1]])
            s = x.sum(0)
            up += (s >= 3000).sum()
            down += (s == 0).sum()
            x = x[:, (s > 0) & (s < 3000)]
            if x.shape[1] == 0:
                break
        print("lam %.2f  up %.3f  zero %.3f  undecided %.3f" % (lam, up/500, down/500, x.shape[1]/500), flush=True)


if __name__ == "__main__":
    {"example": example, "fluid": fluid, "regions": regions, "chain": chain}[sys.argv[1]]()
