"""Tight path for the burst family (units delta = e = 1, rho = e/nu): V'(1 - rho V) = V + 1 - c(1+rho)T on
[0, T*], T* = 1/(1+rho), V(0) = 0; c(rho) is the value with V(T*) = c - 1. rho -> 0 gives e/(e-1)."""
import math
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

def end_gap(c, rho):
    Ts = 1 / (1 + rho)
    f = lambda T, V: [(V[0] + 1 - c * (1 + rho) * T) / (1 - rho * V[0])]
    sol = solve_ivp(f, (0, Ts), [0.0], rtol=1e-11, atol=1e-13)
    return sol.y[0, -1] - (c - 1)

def c_of(rho):
    return brentq(lambda c: end_gap(c, rho), 1.0 + 1e-9, 2.0)

if __name__ == "__main__":
    C = math.e / (math.e - 1)
    assert abs(c_of(1e-9) - C) < 1e-6
    for rho in [0.01, 0.05, 0.25, 1, 4, 16, 100]:
        c = c_of(rho)
        assert c >= C / (1 + rho)                    # Theorem 1
        print("rho %g  c(rho) %.4f  Theorem 1 bound %.4f" % (rho, c, C / (1 + rho)))
