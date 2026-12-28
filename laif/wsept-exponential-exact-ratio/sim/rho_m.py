"""rho(m), the finite-dimensional problem of Theorem 1. Proposition 5: at most m-1 positive sizes are needed.
m = 2: one-dimensional formula. m = 3, 4: free sizes. Larger m: k equal sizes (lower bounds for rho(m))."""
import numpy as np
from scipy.optimize import minimize, minimize_scalar, brentq
from check_small import F, RHO
def ratio(b, m): return sum(.5 + x + x*x for x in list(b) + [0]*(m - len(b)))/F(b, m, m)
def F_equal(k, a, m, steps):
    """k < m equal means a: (m-j) F_j' = z + j a + (j/a)(F_{j-1} - F_j), F_j(0) = j a^2, by RK4."""
    js = np.arange(k + 1); y = js*a*a*1.0; h = m/steps; z = 0.0
    rhs = lambda z, y: (z + js*a + js/a*(np.concatenate(([0], y[:-1])) - y))/(m - js)
    for _ in range(steps):
        k1 = rhs(z, y); k2 = rhs(z + h/2, y + h/2*k1); k3 = rhs(z + h/2, y + h/2*k2); k4 = rhs(z + h, y + h*k3)
        y = y + h/6*(k1 + 2*k2 + 2*k3 + k4); z += h
    return y[k]
def eq(k, m):
    r = minimize_scalar(lambda a: -(m/2 + k*(a + a*a))/F_equal(k, a, m, max(400, 60*m)), bounds=(.7, 6), method="bounded",
                        options=dict(xatol=1e-5))
    return -r.fun, r.x
if __name__ == "__main__":
    u = brentq(lambda u: np.exp(-u)*(u*u + 4*u + 6) - 2*u - 2, .1, 5)
    print("rho(2) formula", 1/(1 - np.exp(-u)/(1 + u)), "u", u, "a", 2/u, "check", ratio([2/u], 2))
    rng = np.random.default_rng(0)
    for m, starts in ((3, 4), (4, 3)):
        best = (0, None)
        for _ in range(starts):
            r = minimize(lambda l: -ratio(np.exp(np.clip(l, -6, 3)), m), rng.normal(0, .7, m - 1), method="Nelder-Mead",
                         options=dict(xatol=1e-5, fatol=1e-10, maxiter=160))
            best = max(best, (-r.fun, [round(float(x), 4) for x in np.exp(r.x)]))
        print("free sizes, m =", m, best, flush=True)
    for m in (2, 3, 4, 5, 6, 8, 10, 20, 40):
        c = int(round(.4488*m)); v = max((*eq(k, m), k) for k in range(max(1, c - 1), min(m - 1, c + 1) + 1))
        print("equal sizes, m =", m, "ratio", round(v[0], 7), "a", round(float(v[1]), 4), "k", v[2], "rho* - ratio %.2e" % (RHO - v[0]), flush=True)
        assert v[0] < RHO
