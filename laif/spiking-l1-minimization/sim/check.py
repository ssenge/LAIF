"""Two-sided spiking network for min |x|_1, A x = b: u = A^T y, y = b t - alpha A k; neuron i spikes when |u_i| > eta. Event-driven, continuous time.
Claims: |A x - b| = |y|/t <= eta sqrt(n) / (sigma_min t);  |x|_1 <= OPT / (1 - alpha L / (2 eta)) at every t, with L = largest squared column norm (neurons spike one after the other)."""
import numpy as np
from scipy.optimize import linprog
g = np.random.default_rng(0); eta = 1.
def run(A, b, alpha, T, marks):
    m, n = A.shape; y = np.zeros(m); k = np.zeros(n); t = 0.; c = A.T@b; out = []; marks = list(marks); K = 0
    while marks:
        u = A.T@y; i = np.argmax(np.abs(u))
        if abs(u[i]) >= eta-1e-12: s = np.sign(u[i]); y -= alpha*s*A[:, i]; k[i] += s; K += 1; continue
        with np.errstate(divide='ignore', invalid='ignore'): dt = np.where(c > 0, (eta-u)/c, np.where(c < 0, (-eta-u)/c, np.inf)).min()
        if t+dt >= marks[0]: h = marks.pop(0)-t; y += b*h; t += h; out.append((t, np.linalg.norm(y)/t, alpha*np.abs(k).sum()/t, alpha*K/t, np.linalg.norm(alpha*A@k/t-b))); continue
        y += b*dt; t += dt
    return out
worst = [0, 0]
for trial in range(30):
    m = int(g.integers(3, 9)); n = int(g.integers(m, 3*m+1)); A = g.normal(size=(m, n)); A /= np.linalg.norm(A, axis=0); b = g.normal(size=m); b /= np.linalg.norm(b)
    q = linprog(np.ones(2*n), A_eq=np.c_[A, -A], b_eq=b); opt = q.fun; v = np.linalg.norm(q.eqlin.marginals); s = np.linalg.svd(A, compute_uv=0).min()
    for alpha in (.5, .1):
        for t, r, l1, tot, r2 in run(A, b, alpha, 0, [1, 3, 10, 30, 100, 300]):
            assert abs(r-r2) < 1e-6 and r*t*s <= np.sqrt(n)+1e-9 and tot*(1-alpha/2) <= opt+1e-9 and l1 >= opt-v*np.sqrt(n)/(s*t)-1e-9; worst[0] = max(worst[0], r*t*s/np.sqrt(n)); worst[1] = max(worst[1], tot*(1-alpha/2)/opt)
print('residual / bound at most %.3f, total spikes / bound at most %.4f' % tuple(worst))
w = [0, 0]
for trial in range(30):
    m = int(g.integers(3, 9)); n = int(g.integers(m, 3*m+1)); A = g.normal(size=(m, n)); b = g.normal(size=m); a = np.linalg.norm(A, axis=0).max(); B = np.linalg.norm(b)
    opt = linprog(np.ones(2*n), A_eq=np.c_[A, -A], b_eq=b).fun; s = np.linalg.svd(A, compute_uv=0).min(); L = np.linalg.norm(A, 2)**2; eps = .2; al = eps/(2*L); h = eps/(a*B)
    y = np.zeros(m); K = 0; N = int(np.ceil(np.sqrt(n)/(s*eps*B)/h))
    if N > 20000: continue
    for j in range(1, N+1):
        y += h*b
        while True:
            u = A.T@y; S = np.where(np.abs(u) > 1, np.sign(u), 0)
            if not S.any(): break
            y -= al*A@S; K += np.abs(S).sum()
        w[0] = max(w[0], al*K/(j*h)/opt)
    w[1] = max(w[1], np.linalg.norm(y)/(N*h)/B)
assert w[0] <= 1+eps and w[1] <= eps+1e-9; print('time steps, eps = 0.2, all neurons at once: largest |x|_1 / OPT %.4f, largest error / |b| at the stated time %.4f' % tuple(w))
