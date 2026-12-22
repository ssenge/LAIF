"""Arbitrarily similar species inside a larger community (lognormal omega, power trade-off k = e^{-u}, sigma = 0.4,
F = 4): the tallest species of the community {x, 0.2, -1.0} is at a singular point x*, s_xx + s_yy > 0 there, and
splitting it into x* -+ eps gives a stable four-species equilibrium for every tested eps."""
import sys, numpy as np
sys.argv = ['pair.py', '0.4', '4']
exec(open('pair.py').read().split('def res_m')[0])
from scipy.optimize import fsolve, brentq
sys.path.insert(0, ".")
from poly2 import total
U = [None, 0.2, -1.0]
def comm(x, guess=(2.5, 1.8, 18.0)):
    u = [x] + U[1:]
    m = np.exp(fsolve(lambda lm: np.log(lam(u, u, np.exp(lm))), np.log(guess), xtol=1e-14)); return u, m
def grad(x, h=1e-5):
    u, m = comm(x); return (np.log(lam(x + h, u, m)[0]) - np.log(lam(x - h, u, m)[0]))/(2*h)
xs = brentq(grad, 1.18, 1.36, xtol=1e-12); u, m = comm(xs)
assert np.all(m > 0) and np.max(abs(lam(u, u, m) - 1)) < 1e-12
S = total(0.4, np.array(u), m, 0)
print(f"singular top species x* = {xs:.8f}, masses {m.round(5)}, s_xx + s_yy = {S:+.5f}")
assert S > 0
for eps in tau*np.array([0.3, 0.1, 0.05, 0.02, 0.01]):
    uu = [xs + eps, xs - eps] + U[1:]
    sol = fsolve(lambda mm: lam(uu, uu, mm) - 1, [m[0]/2, m[0]/2, m[1], m[2]], xtol=1e-14)
    N = sol*np.exp(np.array(uu)); Sm = lambda N: N*lam(uu, uu, N*np.exp(-np.array(uu)))
    Jm = np.zeros((4, 4))
    for j in range(4):
        e = np.zeros(4); e[j] = 1e-6*N[j]; Jm[:, j] = (Sm(N + e) - Sm(N - e))/(2*e[j])
    rad = max(abs(np.linalg.eigvals(Jm))); res = np.max(abs(lam(uu, uu, sol) - 1))
    print(f"eps/tau={eps/tau:.2f}: masses {sol.round(5)}, residual {res:.1e}, spectral radius {rad:.6f}")
    assert np.all(sol > 0) and res < 1e-10 and rad < 1
print("four species with an arbitrarily similar pair coexist stably")
