"""Joint learning of d output neurons with the pruned rule of proofs/PROOFS.md.
Usage: python sim/check.py ode | theorems | sim lambda1,lambda2,... r1,r2,... rate horizon runs seed
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp


def limit(lam, r, W0=None, T=400.0):
    """small-rate ODE for the normalized weights, zero weights stay zero. Returns the limit axes and the list of zeros"""
    lam, r = np.array(lam, float), np.array(r, float)
    d = len(lam)
    W = np.ones((d, d)) / d if W0 is None else W0 / W0.sum(1, keepdims=True)
    alive, t, zeros = W > 0, 0.0, []

    def rhs(_, y):
        w = np.where(alive, y.reshape(d, d), 0.0)
        out = np.zeros((d, d))
        for j in range(d):
            g = lam * w[j]**2 / (lam @ w[j])
            v = g.copy()
            for i in range(j):
                v -= (g @ w[i]) / (w[i] @ w[i]) * w[i]
            v = np.where(alive[j], r[j] * v, 0.0)
            out[j] = v - v.sum() * w[j]
        return out.ravel()

    while t < T:
        idx = [i for i in np.flatnonzero(alive.ravel()) if i >= d]
        events = []
        for i in idx:
            e = lambda _, y, i=i: y[i]
            e.terminal, e.direction = True, -1
            events.append(e)
        s = solve_ivp(rhs, (t, T), W.ravel(), method="DOP853", rtol=1e-10, atol=1e-40, events=events)
        t, W = s.t[-1], s.y[:, -1].reshape(d, d)
        if s.status != 1:
            break
        for i, te in zip(idx, s.t_events):
            if len(te):
                alive[i // d, i % d] = False
                zeros.append(("w%d%d" % (i // d + 1, i % d + 1), round(float(t), 3)))
        W = np.where(alive, W, 0.0)
    p = lam * W
    p /= p.sum(1, keepdims=True)
    return [int(a) + 1 if m > .95 else 0 for a, m in zip(p.argmax(1), p.max(1))], zeros


def ode():
    for lam in ((10, 7.5, 5), (10, 5, 3), (1, .95, .9)):
        axes, zeros = limit(lam, (1, .75, .5))
        print(lam, "ratios (1,.75,.5): axes", axes, "zeros up to t = 50:", [z for z in zeros if z[1] < 50])
    for R in (.1, .3, .5, .7, .9):
        print("lambda = exp(-.01 (0,1,2)), r2/r1 = %.1f: axis of neuron 2:" % R,
              limit(np.exp(-.01 * np.arange(3)), (1, R, R / 2), T=3000 / R)[0][1])


def theorems():
    rng = np.random.default_rng(1)
    for _ in range(100):                                  # Theorem 1, equal weights
        l2, R = rng.uniform(.05, .95), rng.uniform(.1, 2)
        if abs(R - 1) > .05:
            assert limit((1, l2), (1, R))[0] == ([1, 2] if R < 1 else [1, 1])
    for _ in range(40):                                   # Theorem 2, equal weights
        d = int(rng.integers(3, 5))
        lam = np.sort(rng.uniform(.2, 1, d))[::-1]
        if np.min(-np.diff(lam)) > .03:
            assert limit(lam, (1, rng.uniform(1.05, 2)) + (.3,) * (d - 2))[0][:2] == [1, 1]
    print("Theorems 1 and 2: all random cases agree")


def sim(lam, r, rate, horizon, runs, seed):
    from numba import njit

    @njit
    def run(lam, al, steps, runs, seed):
        np.random.seed(seed)
        d = len(lam)
        out = np.zeros((runs, d, d))
        V, D = np.zeros((d, d)), np.zeros(d)
        for n in range(runs):
            W = np.ones((d, d)) / d
            for _ in range(steps):
                for j in range(d):
                    total = 0.0
                    for i in range(d):
                        total += lam[i] * W[j, i]
                    u, b, c = np.random.random() * total, 0, lam[0] * W[j, 0]
                    while u >= c and b < d - 1:
                        b += 1
                        c += lam[b] * W[j, b]
                    for i in range(d):
                        D[i] = al[j] * W[j, i] * (2 * np.random.random() - 1 + (i == b))
                        V[j, i] = W[j, i] + D[i]
                    for l in range(j):
                        dot = sq = 0.0
                        for i in range(d):
                            dot += D[i] * W[l, i]
                            sq += W[l, i]**2
                        for i in range(d):
                            V[j, i] -= dot / sq * W[l, i]
                    for i in range(d):
                        if W[j, i] == 0 or V[j, i] <= 0:
                            V[j, i] = 0
                for j in range(d):
                    total = V[j].sum()
                    for i in range(d):
                        W[j, i] = V[j, i] / total
            out[n] = W
        return out

    lam, r = np.array(lam), np.array(r)
    W = run(lam, rate * r, int(horizon / rate), runs, seed)
    p = lam * W
    p /= p.sum(2)[:, :, None]
    done = (p.max(2) > .9).all(1)
    right = (p.argmax(2) == np.arange(len(lam))).all(1) & done
    print("rate %g: right %d, wrong %d, undecided %d, last own weight pruned %.2f"
          % (rate, right.sum(), (done & ~right).sum(), (~done).sum(), (W[:, -1, -1] == 0).mean()))


if __name__ == "__main__":
    a = sys.argv
    if a[1] == "sim":
        v = lambda s: [float(x) for x in s.split(",")]
        sim(v(a[2]), v(a[3]), float(a[4]), float(a[5]), int(a[6]), int(a[7]))
    else:
        {"ode": ode, "theorems": theorems}[a[1]]()
