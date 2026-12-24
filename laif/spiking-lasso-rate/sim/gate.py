import numpy as np
from scipy.optimize import nnls
g = np.random.default_rng(0); w = 0
for trial in range(24):
    m = int(g.integers(3, 9)); n = int(g.integers(m, 3*m+1)); A = g.normal(size=(m, n)); A /= np.linalg.norm(A, axis=0); s = g.normal(size=m); s /= np.linalg.norm(s); b = A.T@s; lam = .1*b.max(); C = A.T@A; d = b-lam
    # solution: min |Ax-s|^2/2 + lam sum x, projected Newton by long accelerated gradient
    x = np.zeros(n); z = x; L = np.linalg.eigvalsh(C)[-1]; q = 1.
    for _ in range(60000): xn = np.maximum(z-(C@z-d)/L, 0); qn = (1+np.sqrt(1+4*q*q))/2; z = xn+(q-1)/qn*(xn-x); x, q = xn, qn
    f = lambda x: x@C@x/2-d@x
    fs = f(x); X = x.sum(); out = []
    for alpha in (1., .2):
        v = np.zeros(n); k = np.zeros(n); t = 0.; t0 = 1/d.max(); marks = [10., 100., 1000., 4000.]; row = []
        while marks:
            i = int(np.argmax(v))
            if v[i] >= 1-1e-12: v -= alpha*C[:, i]; k[i] += 1; continue
            with np.errstate(divide='ignore'): dt = np.where(d > 0, (1-v)/d, np.inf).min()
            if t+dt >= marks[0]:
                h = marks.pop(0)-t; v += d*h; t += h; D = f(alpha*k/t)-fs; B = (t0*abs(fs)+X*np.log(t/t0))/t if t > t0 else np.inf; assert D <= B+1e-9; w = max(w, D/B); mu = -(d-C@x); mu[mu < 1e-6] = 0; z = A@(alpha*k-t*x); assert abs(t*t*D-(z@z/2+t*mu@(alpha*k))) < 1e-3*(1+t*t*1e-6); row.append((round(D*t, 4), round(float(np.linalg.norm(z)), 3), round(float(mu@(alpha*k)), 4))); continue
            v += d*dt; t += dt
        out.append((alpha, row))
    if trial < 8: print(m, n, '(t D, |z|, mu.alpha k) at t = 10, 100, 1000, 4000:', out)
print('largest value / bound', round(w, 3))
