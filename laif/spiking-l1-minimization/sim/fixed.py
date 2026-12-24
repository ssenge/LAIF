"""Fixed spike strength alpha (threshold 1, unit columns, 8 x 20): largest | |x(t)|_1 / OPT - 1 | for t in [T/2, T]. The dual solution is unique if the optimal x has 8 nonzero entries."""
import numpy as np
from scipy.optimize import linprog
g = np.random.default_rng(1)
def one(A, b, alpha, T):
    m, n = A.shape; r = linprog(-b, A_ub=np.r_[A.T, -A.T], b_ub=np.ones(2*n), bounds=(None, None)); v = r.x; opt = -r.fun; tight = A.T@v; nz = (np.abs(linprog(np.ones(2*n), A_eq=np.c_[A, -A], b_eq=b).x) > 1e-7).sum()
    y = np.zeros(m); k = np.zeros(n); t = 0.; c = A.T@b; last = 0.; wrong = 0; dev = 0
    while t < T:
        u = A.T@y; i = np.argmax(np.abs(u))
        if abs(u[i]) >= 1-1e-12:
            s = np.sign(u[i]); y -= alpha*s*A[:, i]; k[i] += s
            if s*tight[i] < 1-1e-7: wrong += 1; last = t
            if t > T/2: dev = max(dev, abs(alpha*np.abs(k).sum()/(opt*t)-1))
            continue
        with np.errstate(divide='ignore', invalid='ignore'): dt = np.where(c > 0, (1-u)/c, np.where(c < 0, (-1-u)/c, np.inf)).min()
        y += b*dt; t += dt
    return dev, int(nz), last > T/2
for sparse in (False, True):
    for alpha in (.5, .1):
        R = []
        for _ in range(15):
            A = g.normal(size=(8, 20)); A /= np.linalg.norm(A, axis=0); b = A[:, :3]@g.choice([-1, 1], 3)*g.random() if sparse else g.normal(size=8); b /= np.linalg.norm(b); R.append(one(A, b, alpha, 10000))
        for name, D in (('unique dual', [q[0] for q in R if q[1] == 8]), ('several', [q[0] for q in R if q[1] < 8])):
            if D: print('sparse x' if sparse else 'random b', 'alpha', alpha, name, len(D), 'problems, off by more than 0.2 %%: %d, median %.4f %%, largest %.3f %%' % (sum(d > .002 for d in D), 100*np.median(D), 100*max(D)), flush=True)
