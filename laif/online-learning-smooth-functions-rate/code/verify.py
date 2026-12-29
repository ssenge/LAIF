"""Numerical checks for proof.md (standard library only, floating point, fixed seed).

These are tests of the written proofs, not a replacement for them.
Notation: p = 1 + d, q = 1 + e, with d, e in (0,1).
Run: python verify.py
"""
import bisect
import math
import random

R = random.Random(20261229)
FAIL = []


def report(name, value, need, ok):
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {value:.6g} (need {need})")
    if not ok:
        FAIL.append(name)


def floor_inv(x):
    return math.floor(1 / x + 1e-9)


# ---------------------------------------------------------------- inequalities
def lemma2(n=400000):
    """G(z) >= (e/4) min(z^2, |z|^q), with G as in the proof of Lemma 2."""
    worst = math.inf
    for _ in range(n):
        q = 1 + R.uniform(0.001, 0.999)
        B = math.exp(R.uniform(0, 8))
        z = R.choice((-1, 1)) * math.exp(R.uniform(-4, 6))
        G = abs(1 + z) ** q + B * abs(1 - z / B) ** q - 1 - B
        worst = min(worst, G / ((q - 1) * min(z * z, abs(z) ** q)))
    report("Lemma 2, min of G/(e min(z^2,|z|^q))", worst, ">= 0.25", worst >= 0.25)


def lemma4():
    """1-(1-t)^h >= h t^(1+h) for 0 < t <= 1/2 and h > 0 (also h > 1)."""
    worst = math.inf
    for i in range(300):
        h = 10 ** (-4 + 6 * i / 299)
        for j in range(1, 501):
            t = j / 1000
            worst = min(worst, -math.expm1(h * math.log1p(-t)) / (h * t ** (1 + h)))
    report("Lemma 4, min of (1-(1-t)^h)/(h t^(1+h))", worst, ">= 1", worst >= 1)


def constants(n=300000):
    up = diag = sq = lev = kap = 0.0
    low = tau = low_c = math.inf
    for _ in range(n):
        e = 10 ** R.uniform(-5, 0) * 0.9999
        d = e * 10 ** R.uniform(-5, 0)
        s = (1 + d) / (1 - d)
        r = (1 - e) * s
        if r < 1:
            h = d / (1 - d)
            tau = min(tau, ((s - (1 + h) * r) / (1 - r) - 1) / (2 * d))
        if d < e:
            k = d * (1 + e) / (e - d)
            kap = max(kap, (4 + 6 / k) / (10 * e / d))
            t1 = (4 / e) ** ((1 + d) / (1 + e)) * (4 + 6 / k) ** ((e - d) / (1 + e))
        else:
            t1 = 4 / e
        t2 = (4 / e) ** ((1 + d) / 2) * (10 / d) ** ((1 - d) / 2)
        sq = math.sqrt(d * e)
        up = max(up, (t1 + t2) * sq)
        diag = max(diag, 4 + 4 ** ((1 + e) / 2))
        g = math.sqrt(d / e)
        lev = max(lev, (((1 + g) ** (1 + e) + (1 - g) ** (1 + e)) / 2 - 1) / d if d > 1e-6 else 0)
        low = min(low, g ** (1 + d) * math.exp(-(1 + d) / (1 + e)) / (8 * d) * sq)
        k = floor_inv(e)
        low_c = min(low_c, k * (2 ** (-k * e / (1 + e)) / 2) ** (1 + d) * e)
    report("Theorem A, max of explicit bound * (de)^(1/2)", up, "<= 19", up <= 19)
    report("Theorem A, max of (4+6/kappa)/(10e/d)", kap, "<= 1", kap <= 1 + 1e-12)
    report("Theorem A, case r<1, min of (tau-1)/(2d)", tau, ">= 1", tau >= 1 - 1e-6)
    report("Theorem D, max of explicit bound * e", diag, "<= 8", diag <= 8)
    report("Theorem B, max of (level factor - 1)/d", lev, "<= 1", lev <= 1 + 1e-6)
    report("Theorem B, min of explicit bound * (de)^(1/2)", low, ">= 0.038", low >= 0.038)
    report("Theorem C, min of explicit bound * e", low_c, ">= 1/32", low_c >= 1 / 32)


# ----------------------------------------------------------------------- games
class Game:
    """Known points, the loss of a learner, and the sums of Lemmas 3 and 4."""

    def __init__(self, p, x, y):
        self.p, self.X, self.Y, self.loss, self.log = p, [x], [y], 0.0, []

    def look(self, x):
        """prediction of LININT, slope and distance to the nearest known point"""
        X, Y = self.X, self.Y
        i = bisect.bisect(X, x)
        if i == 0:
            return Y[0], 0.0, X[0] - x
        if i == len(X):
            return Y[-1], 0.0, x - X[-1]
        m = (Y[i] - Y[i - 1]) / (X[i] - X[i - 1])
        return Y[i - 1] + m * (x - X[i - 1]), m, min(x - X[i - 1], X[i] - x)

    def ask(self, x, guess, y):
        _, m, dist = self.look(x)
        self.log.append((abs(m), dist))
        self.loss += abs(guess - y) ** self.p
        i = bisect.bisect(self.X, x)
        self.X.insert(i, x)
        self.Y.insert(i, y)

    def action(self, q):
        X, Y = self.X, self.Y
        return sum((X[i + 1] - X[i]) ** (1 - q) * abs(Y[i + 1] - Y[i]) ** q for i in range(len(X) - 1))


LEARNERS = {
    "interpolation": lambda lin, lo, hi: lin,
    "left neighbour": lambda lin, lo, hi: lo,
    "random": lambda lin, lo, hi: R.uniform(min(lo, hi), max(lo, hi)),
    "noisy": lambda lin, lo, hi: lin + 0.1 * R.gauss(0, 1) * abs(hi - lo),
    "constant": lambda lin, lo, hi: -0.05,
}


def play_B(d, e, learner, kmax=11):
    p, q = 1 + d, 1 + e
    k, g, m0 = min(kmax, floor_inv(d)), math.sqrt(d / e), math.exp(-1 / q)
    G = Game(p, 0.0, 0.0)
    G.ask(1.0, learner(0.0, 0.0, 0.0), m0)
    need = 0.0
    for j in range(1, k + 1):
        pts = list(zip(G.X, G.X[1:], G.Y, G.Y[1:]))
        R.shuffle(pts)
        for a, b, u, v in pts:
            lin, c = (u + v) / 2, g * (v - u) / 2
            guess = learner(lin, u, v)
            G.ask((a + b) / 2, guess, lin - c if guess >= lin else lin + c)
        need += 0.5 * 2 ** (-j * d) * (g * m0) ** p
    return G, need


def play_C(d, e, learner):
    p, q = 1 + d, 1 + e
    k = floor_inv(e)
    h = 2 ** (-k * e / q)
    G = Game(p, 0.0, 0.0)
    G.ask(1.0, learner(0.0, 0.0, 0.0), h)
    a, b = 0.0, 1.0
    for _ in range(k):
        x = (a + b) / 2
        guess = learner(h / 2, 0.0, h)
        y = 0.0 if guess >= h / 2 else h
        G.ask(x, guess, y)
        a, b = (x, b) if y == 0.0 else (a, x)
    return G, k * (h / 2) ** p


def upper(d, e):
    return 8 / e if e <= d else 19 / math.sqrt(d * e)


def games():
    lo_ratio, act, up_ratio = math.inf, 0.0, 0.0
    for d, e in ((0.1, 0.1), (0.1, 0.3), (0.1, 0.9), (0.3, 0.5), (0.9, 0.95), (0.02, 0.5)):
        for name, f in LEARNERS.items():
            G, need = play_B(d, e, f)
            lo_ratio, act = min(lo_ratio, G.loss / need), max(act, G.action(1 + e))
            if name == "interpolation":
                up_ratio = max(up_ratio, G.loss / upper(d, e))
    for d, e in ((0.5, 0.1), (0.9, 0.3), (0.1, 0.05), (0.9, 0.9), (0.05, 0.05), (0.3, 0.9)):
        for name, f in LEARNERS.items():
            G, need = play_C(d, e, f)
            lo_ratio, act = min(lo_ratio, G.loss / need), max(act, G.action(1 + e))
            if name == "interpolation":
                up_ratio = max(up_ratio, G.loss / upper(d, e))
    report("Theorems B and C as games, min of loss/claimed loss", lo_ratio, ">= 1", lo_ratio >= 1 - 1e-9)
    report("Theorems B and C as games, max q-action", act, "<= 1", act <= 1 + 1e-9)

    # interpolation against random functions with q-action exactly 1, random orders
    r3 = r4 = 0.0
    for _ in range(400):
        d, e = R.uniform(0.02, 0.98), R.uniform(0.02, 0.98)
        n = R.choice((5, 30, 200))
        xs = sorted({0.0, 1.0, *(R.random() ** R.choice((1, 4, 12)) for _ in range(n))})
        L = [b - a for a, b in zip(xs, xs[1:])]
        slope = [R.choice((-1, 1)) * R.random() / l ** R.uniform(0, 1) for l in L]
        norm = sum(l * abs(s) ** (1 + e) for l, s in zip(L, slope)) ** (1 / (1 + e))
        ys = [0.0]
        for l, s in zip(L, slope):
            ys.append(ys[-1] + l * s / norm)
        pts = list(zip(xs, ys))
        R.shuffle(pts)
        G = Game(1 + d, *pts[0])
        for x, y in pts[1:]:
            G.ask(x, G.look(x)[0], y)
        up_ratio = max(up_ratio, G.loss / upper(d, e))
        for h in (0.05, 0.5, 1.0, 3.0):
            r3 = max(r3, sum(t ** (1 + h) for _, t in G.log) / (4 + 6 / h))
            r4 = max(r4, sum(m * t ** (1 + h) for m, t in G.log) * h)
    report("Theorems A and D as games, max of LININT loss/bound", up_ratio, "<= 1", up_ratio <= 1)
    report("Lemma 3 on random query orders, max of sum/bound", r3, "<= 1", r3 <= 1)
    report("Lemma 4 on random query orders, max of sum/bound", r4, "<= 1", r4 <= 1)


if __name__ == "__main__":
    lemma2()
    lemma4()
    constants()
    games()
    print("all checks passed" if not FAIL else f"FAILED: {FAIL}")
    raise SystemExit(bool(FAIL))
