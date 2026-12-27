"""Float, vectorized port of mrc.py (exact event-driven MRC_R). Same logic; tolerance eps on completion."""
import numpy as np
def run(p, R, eps=1e-11, maxsteps=10**6):
    p = np.asarray(p, float); n = len(p); e = np.zeros(n); done = np.zeros(n, bool)
    Fc = 0.0; steps = 0
    while True:
        unf = np.flatnonzero(~done); N = len(unf)
        if N == 0: break
        j = unf[0]
        if N == 1:
            Fc += N * (p[j] - e[j]); break
        steps += 1
        if steps > maxsteps: raise RuntimeError("steps")
        wait = unf[1:]; ell = e[wait[0]]
        es = np.sort(e); phi = e.sum() + float(np.dot(es, np.arange(n - 1, -1, -1)) - 0.0) if False else None
        # phi = sum e + sum_{i<j} min(e_i,e_j): sorted ascending, element at rank r is min with (n-1-r) others
        phi = es.sum() + float(np.dot(es, np.arange(n - 1, -1, -1)))
        D = Fc - R * phi
        gc = 1 + int(np.sum(e > e[j] + eps))
        gr = 1 + int(np.sum(e[np.arange(n) != j] > ell + eps)) + N / 2.0
        tol = 1e-9 * (1.0 + abs(Fc)); neg = D < -tol
        if neg or gc >= N / R: a = 1.0
        else: a = (gr - N / R) / (gr - gc)
        rw = (1 - a) / (N - 1)
        c = []
        if a > 0: c.append((p[j] - e[j]) / a)
        if rw > 0: c.extend(((p[wait] - ell) / rw).tolist())
        if neg:
            rateD = N - R * (a * gc + (1 - a) * gr)
            if rateD > 0: c.append(-D / rateD)
        dn = p[done]
        if dn.size:
            if a > 0:
                m = dn[dn > e[j] + eps]
                if m.size: c.extend(((m - e[j]) / a).tolist())
            if rw > 0:
                m = dn[dn > ell + eps]
                if m.size: c.extend(((m - ell) / rw).tolist())
        c = [x for x in c if x > eps * 0.01]
        dt = min(c)
        Fc += N * dt
        e[j] += a * dt
        e[wait] += rw * dt
        fin = (~done) & (e >= p - eps)
        e[fin] = p[fin]; done |= fin
    return Fc
def opt(p):
    ps = np.sort(np.asarray(p, float)); n = len(ps); return float(np.dot(np.arange(n, 0, -1), ps))
def eta(p):
    p = list(p); return sum(max(0.0, p[i] - p[k]) for i in range(len(p)) for k in range(i + 1, len(p)))
def consts(R):
    c = R * (1 - (1 - (R + 2) / R**2) ** (R / (R + 2))); return c, (R - c) / (R - 2)
if __name__ == "__main__":
    import sys, random; sys.path.insert(0, '/Users/sebastian.senge/Documents/src/Research/LAIF/main/tmp/ClassicOnline/wt/laif/nonclairvoyant-smoothness/sim')
    from fractions import Fraction as F
    import mrc
    random.seed(3); worst = 0
    for _ in range(200):
        n = random.randint(2, 7); p = [random.randint(1, 20) for _ in range(n)]
        a = float(mrc.run([F(x) for x in p], F(3))); b = run(p, 3.0); worst = max(worst, abs(a - b) / a)
    print("max rel diff vs exact", worst)
