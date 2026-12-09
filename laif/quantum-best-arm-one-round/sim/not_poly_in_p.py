# One query to the rotation oracle O = R_y(2 theta), p = sin^2 theta, then a Hadamard:
# Pr[0] = 1/2 + sqrt(p(1-p)), which is not a polynomial in p (it is a trig polynomial in theta).
import numpy as np
H = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
def pr0(p):
    t = np.arcsin(np.sqrt(p)); O = np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])
    return abs((H @ O @ np.array([1, 0]))[0]) ** 2
ps = np.linspace(0.01, 0.99, 99)
vals = np.array([pr0(p) for p in ps])
assert np.allclose(vals, 0.5 + np.sqrt(ps * (1 - ps)))
# no polynomial of degree <= 10 in p fits it on [0,1] (the derivative blows up at p = 0)
fit = np.polynomial.polynomial.polyfit(ps, vals, 10)
assert np.max(np.abs(np.polynomial.polynomial.polyval(ps, fit) - vals)) > 1e-4
print("ok")
