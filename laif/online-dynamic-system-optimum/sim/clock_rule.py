"""Explicit clock rule (delta = 1): share of arrivals sent to link 2 at time t is
p(t) = (1/nu) int_{theta alive at t} e(theta) g((U(t)-U(theta))/nu) dtheta, g(x) = e^x/(e-1) on [0,1).
Checks: 0 <= p <= 1; optimum formula int max_{t-1<=s<=t}(N(t)-N(s)) dt against the LP; cost <= e/(e-1) OPT.
Also the tight path of the remark on bursts that stop completely."""
import math, random, sys, pathlib
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from two_links import opt_two_links, families, random_instance
from bursts import c_of
from scipy.integrate import solve_ivp
C = math.e / (math.e - 1)
trap = lambda f, dt: (f.sum() - (f[0] + f[-1]) / 2) * dt
def H(x):                                           # int_0^x of the moved fraction G = (e^x-1)/(e-1), capped at 1
    x = np.maximum(x, 0); z = np.minimum(x, 1)
    return (np.expm1(z) - z) / (math.e - 1) + (x - z)

def run(u, dt, nu):
    u = np.array(u); n = len(u); w = round(1 / dt)
    U = np.r_[0, np.cumsum(u) * dt]; N = U - nu * dt * np.arange(n + 1)
    ex = np.maximum(u - nu, 0) * dt
    D = np.array([N[j] - N[max(j - w, 0):j + 1].min() for j in range(n + 1)])
    y = np.zeros(n); pmax = 0
    for j in range(n):                              # moves during cell j by cohorts of cells i <= j
        i = np.flatnonzero(ex[:j + 1])
        if not len(i): continue
        m = np.minimum.accumulate(N[j + 1:0:-1])[::-1][i]  # min N on [i+1, j+1]
        f = np.clip((m - N[i]) / ex[i], 0, 1)       # part of the cell still waiting at the end of cell j
        top = U[i] + f * (U[i + 1] - U[i])
        mv = lambda V: nu * (H((V - U[i]) / nu) - H((V - top) / nu))
        y[j] = (ex[i] / (u[i] * dt) * (mv(U[j + 1]) - mv(U[j]))).sum()
        assert y[j] <= u[j] * dt + 1e-10
    X = N - np.r_[0, np.cumsum(y)]; Q = X - np.minimum.accumulate(X)
    return trap(Q, dt) + y.sum(), trap(D, dt)

if __name__ == "__main__":
    for dt in (0.02, 0.01):
        rng = random.Random(7); w = gap = 0
        inst = list(families(dt, 1.0)) + [random_instance(rng, int(5 / dt), dt, 1.0) for _ in range(15)]
        for u in inst:
            a, o = run(u, dt, 1.0)
            if o < 1e-6: continue
            w = max(w, a / o)
            if dt == 0.02: gap = max(gap, abs(opt_two_links(u, dt, 1.0) - o) / o)
        print("dt", dt, "inflows", len(inst), "worst ratio %.4f" % w, "C %.4f" % C, "LP gap %.1e" % gap)
    for rho in (1e-9, .01, .25, 1, 4, 100):
        c = c_of(rho); f = lambda T, V: [(V[0] + 1 - c * (1 + rho) * T) / (1 - rho * V[0])]
        s = solve_ivp(f, (0, 1 / (1 + rho)), [0.0], rtol=1e-11, atol=1e-13, max_step=1e-2/(1+rho))
        d = [f(t, [v])[0] for t, v in zip(s.t, s.y[0])]
        print("rho", rho, "c %.5f" % c, "V' in [%.4f, %.4f]" % (min(d), max(d)), "max rho V %.3f" % (rho * s.y[0].max()))
