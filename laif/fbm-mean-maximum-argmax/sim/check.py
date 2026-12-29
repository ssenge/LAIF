"""Floating-point checks, no proof. (1) Both sides of E max B_H = sqrt(2/pi) E tau^(2H-1) on a grid, H = 0.75.
(2) The closed form (7) of a(s,u) against its definition (5), by numerical integration. A few seconds.
In (1) the direct side has a standard error of about 0.003, as large as its distance from 1/(H sqrt(2 pi)) = 0.5319; it only shows consistency. The tau side,
about 0.5286(2), does separate the two values."""
import numpy as np
from mpmath import mp, mpf, quad, sqrt, log, atan, pi
rng = np.random.default_rng(1)
H, n, m = 0.75, 1024, 40000
t = np.arange(1, n + 1) / n
L = np.linalg.cholesky(.5 * (t[:, None]**(2*H) + t**(2*H) - abs(t[:, None] - t)**(2*H)))
c = .5 * (1 + t**(2*H) - (1 - t)**(2*H)); A = []; B = []
for _ in range(m // 2000):
    X = rng.normal(size=(2000, n)) @ L.T
    A.append(np.maximum(X.max(1), 0)); Y = np.c_[np.zeros(2000), X - X[:, -1:] * c]
    k = np.r_[0, t][Y.argmax(1)]; B.append((2/np.pi)**.5 * (k**(2*H-1) + (1-k)**(2*H-1)) / 2)
A = np.concatenate(A); B = np.concatenate(B); ea, eb = A.std()/m**.5, B.std()/m**.5
print("E max %.4f(%.0f)  sqrt(2/pi) E tau^(2H-1) %.4f(%.0f)  1/(H sqrt(2 pi)) %.4f" % (A.mean(), 1e4*ea, B.mean(), 1e4*eb, 1/(H*(2*np.pi)**.5)))
assert abs(A.mean() - B.mean()) < 4*ea + 0.004      # 0.004: allowance for the grid
mp.dps = 20; K = 2*sqrt(2/pi)
def closed(s, p):
    l = s + p; r = 1 - l; u = 1 - p; w = 1 - s; F = atan(sqrt(s/p))
    S = r*s*F + r*sqrt(w*(1+p))*atan(sqrt((1+p)*s/(w*p))) - sqrt(r)*atan(sqrt(s/(p*r))); q = K/sqrt(l)
    return -(K*pi*sqrt(r)*((s-p)/2 + sqrt(p*w)) + 2*q*S - q*sqrt(p*s)*log(u/s) - r*q*(l*F + (p-s)*(pi/2-F) + sqrt(p*s)*log(4*p*s/l)))
def direct(s, p):
    l = s + p; r = 1 - l; u = 1 - p; W = lambda z: K*sqrt((z+p)*(s-z)/l); dW = lambda z: K/sqrt(l)*(s-p-2*z)/(2*sqrt((z+p)*(s-z)))
    dI = lambda x: K/sqrt(r)*(s+u-2*x)/(2*sqrt((x-s)*(u-x)))
    f = lambda g, d, a, b: quad(lambda v: g(v)*d(v), [a, (a+b)/2, b])
    return -(f(lambda x: log(u-x)-log(s-x), dW, 0, s) + f(lambda x: log(u-x), dI, s, u)
             - r*(f(lambda x: log(1-x), dW, 0, s) + f(lambda x: log(1-x), dI, s, u) + f(lambda z: log(-z), dW, -p, 0)))
for s, p in ((.1, .3), (.6, .2), (.02, .05), (.45, .5)):
    x, y = closed(mpf(s), mpf(p)), direct(mpf(s), mpf(p)); print("a(s,u): closed %.9f  definition %.9f" % (x, y)); assert abs(x-y) < 1e-6
print("ok")
