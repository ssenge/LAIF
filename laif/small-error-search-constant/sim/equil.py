"""Candidate scaled zero density rho(u)=1 on [0,a], (2/pi) arctan(sqrt(a/(u-a))) on (a,inf), a=1/4.
U(u) = int ln|1-u/v| rho(v) dv. Expect U = const = -alpha on the free region (u>a), U<=? on [0,a]."""
import numpy as np
from scipy.integrate import quad
a = 0.25
rho = lambda v: 1.0 if v <= a else (2 / np.pi) * np.arctan(np.sqrt(a / (v - a)))
tail = lambda v: 1 / (np.pi * np.sqrt(v))
def U(u):
    f = lambda v: np.log(abs(1 - u / v)) * rho(v)
    pts = sorted({a, u})
    tot = 0.0; edges = [0.0] + pts + [10 * max(u, 1)]
    for lo, hi in zip(edges[:-1], edges[1:]):
        tot += quad(f, lo, hi, limit=400, points=[x for x in (u, a) if lo < x < hi])[0]
    g = lambda v: np.log(abs(1 - u / v)) * rho(v)
    tot += quad(g, edges[-1], np.inf, limit=400)[0]
    return tot
print("mass defect", quad(lambda v: rho(v) - tail(v), 0, a)[0] + quad(lambda v: rho(v) - tail(v), a, np.inf, limit=400)[0])
for u in (0.05, 0.15, 0.25, 0.3, 0.5, 1, 2, 5, 20):
    print(u, U(u))
