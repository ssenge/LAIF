"""|z| = t |A x - A x*| over long times: instant spikes with alpha = 2, 1, 0.3 (threshold 1), and exponential synapses."""
import numpy as np
def solve(C, d, L):
    x = np.zeros(len(d)); z = x; r = 1.
    for _ in range(100000): xn = np.maximum(z-(C@z-d)/L, 0); rn = (1+np.sqrt(1+4*r*r))/2; z = xn+(r-1)/rn*(xn-x); x, r = xn, rn
    return x
g = np.random.default_rng(3); T = 4000.
for trial in range(8):
    m, n = int(g.integers(3, 7)), int(g.integers(5, 13)); out = []
    for kind in ('I', 'II'):
        A = g.normal(size=(m, n)) if kind == 'I' else np.abs(g.normal(size=(m, n)))
        A /= np.linalg.norm(A, axis=0); s = A[:, :2]@np.array([1., .7]); d = A.T@s; d = d-.1*d.max(); C = A.T@A; W = C-np.eye(n); x = solve(C, d, np.linalg.eigvalsh(C)[-1])
        for al in ((2., 1., .3) if kind == 'I' else (1.,)):
            v = np.zeros(n); q = np.zeros(n); k = np.zeros(n); t = 0.; hi = [0, 0]; hx = [0, 0]; uniq = (d-C@x < -1e-6)[x <= 1e-9].all() and np.linalg.matrix_rank(A[:, x > 1e-9]) == (x > 1e-9).sum()
            while t < T:
                i = int(np.argmax(v))
                if v[i] >= 1-1e-10:
                    k[i] += 1
                    if kind == 'I': v -= al*C[:, i]
                    else: v[i] -= 1; q[i] += 1
                else:
                    I = W@q if kind == 'II' else np.zeros(n); h = 0.; vh = v
                    while True:
                        lo = np.where(d > 0, (1-vh)/np.maximum(d, 1e-300), np.inf).min(); h += lo; vh = v+d*h-I*(1-np.exp(-h))
                        if kind == 'I' or lo < 1e-11: break
                    v = vh; q = q*np.exp(-h); t += h
                hi[int(t > T/2)] = max(hi[int(t > T/2)], np.linalg.norm(A@(al*k-t*x))); hx[int(t > T/2)] = max(hx[int(t > T/2)], np.linalg.norm(al*k-t*x))
            out.append((kind, al, round(hi[0], 2), round(hi[1], 2), 'rates' if uniq else 'not unique', round(hx[0], 2), round(hx[1], 2)))
    print(m, n, '(network, alpha, max |z| in first half, in second half):', out, flush=True)
