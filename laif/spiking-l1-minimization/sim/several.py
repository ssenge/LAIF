"""Fixed spike strength with several dual solutions: b from an x with 3 nonzero entries, 8 x 20, unit columns, threshold 1.
W = directions inside the set of dual solutions. The input and tight spikes must leave the part of y in W unchanged; the other spikes must stop."""
import numpy as np
from scipy.optimize import linprog
g = np.random.default_rng(7); m, n, r = 8, 20, 3; done = 0
while done < 15:
    A = g.normal(size=(m, n)); A /= np.linalg.norm(A, axis=0); z = np.zeros(n); z[:r] = g.choice([-1, 1], r)*(.3+g.random(r)); b = A@z; q = np.linalg.norm(b); b /= q; z /= q
    opt = linprog(np.ones(2*n), A_eq=np.c_[A, -A], b_eq=b).fun
    if abs(np.abs(z).sum()-opt) > 1e-8: continue
    # v0: dual solution with the largest slack g on all other neurons (relative interior)
    S = np.sign(z[:r]); R = np.r_[A[:, r:].T, -A[:, r:].T]; lp = linprog(np.r_[np.zeros(m), -1], A_ub=np.c_[R, np.ones(len(R))], b_ub=np.ones(len(R)), A_eq=np.c_[A[:, :r].T, np.zeros(r)], b_eq=S, bounds=(None, None)); v0 = lp.x[:m]; gap = lp.x[m]
    if gap < .02: continue
    Q = np.linalg.qr(A[:, :r])[0]; P = np.eye(m)-Q@Q.T; assert np.linalg.norm(P@b) < 1e-9; done += 1; out = []
    for alpha, T in ((.5, 4000), (.1, 4000), (.02, 1000)):
        y = np.zeros(m); k = np.zeros(n); t = 0.; c = A.T@b; last = 0.; other = 0; K = 0; dev = 0
        while t < T:
            u = A.T@y; i = np.argmax(np.abs(u))
            if abs(u[i]) >= 1-1e-12:
                s = np.sign(u[i]); w = P@y; y -= alpha*s*A[:, i]; k[i] += s; K += 1
                if i < r and s == S[i]: assert np.linalg.norm(P@y-w) < 1e-9
                else: other += 1; last = t
                continue
            with np.errstate(divide='ignore', invalid='ignore'): dt = np.where(c > 1e-13, (1-u)/c, np.where(c < -1e-13, (-1-u)/c, np.inf)).min()
            y += b*dt; t += dt
            if t > T/2: dev = max(dev, abs(alpha*K/opt-t))
        out.append((alpha, other, round(last, 1), round(dev, 2)))
    print('gap %.2f' % gap, '(alpha, other spikes, time of the last one, largest |alpha K / OPT - t| for t > T/2):', out, flush=True)
