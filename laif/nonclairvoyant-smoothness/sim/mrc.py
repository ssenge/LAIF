"""Event-driven exact simulation of MRC_R (Algorithm 1 of arXiv 2610.32503), predicted order = index order.
State: e[i] elapsed, done[i], sizes p[i] (revealed at completion). Exact Fractions, so ties are exact."""
from fractions import Fraction as F
import sys

def phi(e):
    s = sum(e); n = len(e)
    return s + sum(min(e[i], e[j]) for i in range(n) for j in range(i + 1, n))

def run(p, R, maxsteps=100000, trace=None):
    p = [F(x) for x in p]; R = F(R); n = len(p)
    e = [F(0)] * n; done = [False] * n
    t = F(0); Fc = F(0); steps = 0
    while not all(done):
        steps += 1
        if steps > maxsteps: raise RuntimeError("too many steps")
        unf = [i for i in range(n) if not done[i]]; N = len(unf)
        j = unf[0]
        if N == 1:
            dt = p[j] - e[j]; Fc += N * dt; t += dt; e[j] = p[j]; done[j] = True; break
        wait = unf[1:]; ell = e[wait[0]]
        assert all(e[i] == ell for i in wait), "waiting jobs not at common level"
        D = Fc - R * phi(e)
        gc = 1 + sum(1 for i in range(n) if e[i] > e[j])
        gr = 1 + sum(1 for i in range(n) if i != j and e[i] > ell) + F(N, 2)
        if D < 0 or gc >= F(N) / R: a = F(1)
        else: a = (gr - F(N) / R) / (gr - gc)
        rw = (1 - a) / (N - 1)
        # candidate event times
        cands = []
        if a > 0: cands.append((p[j] - e[j]) / a)
        if rw > 0:
            for i in wait: cands.append((p[i] - ell) / rw)
        # D reaches 0 from negative (commit branch)
        if D < 0:
            rateD = N - R * (a * gc + (1 - a) * gr)
            if rateD > 0: cands.append(-D / rateD)
        # e_j or ell reaches size of a completed job it has not equalled
        for i in range(n):
            if done[i]:
                if a > 0 and p[i] > e[j]: cands.append((p[i] - e[j]) / a)
                if rw > 0 and p[i] > ell: cands.append((p[i] - ell) / rw)
        cands = [c for c in cands if c > 0]
        dt = min(cands)
        if trace is not None: trace.append((int(N), float(a), float(ell), float(e[j]), float(D), float(dt), float(t)))
        Fc += N * dt; t += dt
        e[j] += a * dt
        for i in wait: e[i] += rw * dt
        for i in range(n):
            if not done[i] and e[i] >= p[i]:
                e[i] = p[i]; done[i] = True
        # re-level waiting jobs that completed: (levels stay equal by construction)
    return Fc  # total completion time

def opt(p):
    ps = sorted(p); n = len(ps); return sum((n - i) * ps[i] for i in range(n))

if __name__ == "__main__":
    n = int(sys.argv[1]); R = F(sys.argv[2])
    c0 = run([1] * n, R) / opt([1] * n)
    print("n", n, "R", R, "equal jobs ratio", float(c0))
    for d in [F(1, 10), F(1, 100), F(1, 1000), F(1, 10**6)]:
        p = [1 + d] + [1] * (n - 1)          # first predicted job slightly too long
        print(" delta", float(d), "first job longer: ratio", float(run(p, R) / opt(p)),
              " last job shorter:", float(run([1] * (n - 1) + [1 - d], R) / opt([1] * (n - 1) + [1 - d])))
