"""Exponential synapses, inhibition only: event-driven, next threshold crossing by safeguarded search on the exact potential v(h) = v + d h - W q (1 - exp(-h))."""
import numpy as np
g = np.random.default_rng(1); w = 0
for trial in range(12):
    m = int(g.integers(4, 9)); n = int(g.integers(4, 13)); A = np.abs(g.normal(size=(m, n)))*(g.random((m, n)) < .6)+1e-3; A /= np.linalg.norm(A, axis=0); s = np.abs(g.normal(size=m))*g.choice([1, 4]); b = A.T@s; lam = .1*b.max(); C = A.T@A; W = C-np.eye(n); d = b-lam
    x = np.zeros(n); z = x; L = np.linalg.eigvalsh(C)[-1]; r = 1.
    for _ in range(60000): xn = np.maximum(z-(C@z-d)/L, 0); rn = (1+np.sqrt(1+4*r*r))/2; z = xn+(r-1)/rn*(xn-x); x, r = xn, rn
    f = lambda x: x@C@x/2-d@x
    fs = f(x); t0 = 1/d.max(); dp = np.maximum(d, 0); Q = W@((1+dp)*(d > 0)); E = np.maximum(Q-.5, 0)*(d > 0)
    v = np.zeros(n); q = np.zeros(n); k = np.zeros(n); t = 0.; row = []; marks = [10., 100., 1000.]
    while marks:
        # smallest h with some v_i(h) >= 1: steps that cannot jump over a crossing (current <= d_i)
        I = W@q; h = 0.
        while True:
            vh = v+d*h-I*(1-np.exp(-h)); lo = np.where(d > 0, (1-vh)/np.maximum(d, 1e-300), np.inf).min()
            if lo < 1e-11 or t+h >= marks[0]: break
            h += lo
        if t+h >= marks[0]:
            h = marks.pop(0)-t; v = v+d*h-I*(1-np.exp(-h)); q *= np.exp(-h); t += h
            assert np.abs(v-(d*t-C@k+W@q)).max() < 1e-6*(1+t); D = f(k/t)-fs; l = np.log(t/t0); B = (t0*abs(fs)+x.sum()*l+(E*(1/t0+dp*l)).sum())/t
            assert D <= B; w = max(w, D/B); row.append((round(t*D, 3), round(t*B, 1))); continue
        v = vh; q *= np.exp(-h); t += h; i = int(np.argmax(v)); v[i] -= 1; k[i] += 1; q[i] += 1
    print(m, n, '(t D, t bound) at t = 10, 100, 1000:', row, flush=True)
print('largest value / bound', round(w, 3))
