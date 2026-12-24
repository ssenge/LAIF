"""Time steps with random delays (0 to 5) and random decay times (0 to 3) for every pair; step length h = c / max d.
Checks the identity w = v - W p, the bound on p, Theorems 1 and 2 with 2X, and follows t |x(t) - x*|."""
import numpy as np
g = np.random.default_rng(4); w1 = w2 = 0
for trial in range(12):
    m, n = int(g.integers(3, 7)), int(g.integers(4, 11)); A = np.abs(g.normal(size=(m, n))); A /= np.linalg.norm(A, axis=0); s = A[:, :2]@np.array([1., .7]); d = A.T@s; d = d-.1*d.max(); C = A.T@A; W = C-np.eye(n)
    x = np.zeros(n); z = x; r = 1.; L = np.linalg.eigvalsh(C)[-1]
    for _ in range(100000): xn = np.maximum(z-(C@z-d)/L, 0); rn = (1+np.sqrt(1+4*r*r))/2; z = xn+(r-1)/rn*(xn-x); x, r = xn, rn
    f = lambda x: x@C@x/2-d@x
    fs = f(x); X = x.sum(); P = d > 0
    for c in (1., .2):
        h = c/d.max(); lag = 1+g.integers(0, int(5/h)+1, size=(n, n)); T = g.random((n, n))*3; dec = np.exp(-h/np.maximum(T, 1e-9)); H = int(lag.max())+1
        # 1 - g(jh) = 1 for j < lag, dec^(j-lag+1) after that; tau = integral of the step function
        tau = h*(lag+dec/(1-dec)); Q = (W*(1+np.maximum(d, 0)*(tau+h))*P).sum(1); dp = np.maximum(d, 0); E = np.maximum(Q-.5, 0)*P
        v = np.zeros(n); k = np.zeros(n); buf = np.zeros((H, n)); res = np.zeros((n, n)); way = np.zeros((n, n)); N = int(3000/h); t0 = None; hi = [0, 0]; I = np.arange(n)
        for a in range(1, N+1):
            arr = buf[(a-lag) % H, I[None, :]]*((a-lag) > 0)
            new = arr+res; out = new*(1-dec); res = new*dec; way -= out   # arrival starts at step lag, then decays
            v += h*d-(W*out).sum(1); sp = v >= 1; t = a*h
            if sp.any() and t0 is None: t0 = t
            v -= sp; k += sp; buf[a % H] = sp; way += sp[None, :]
            if t0 is None: continue
            if a % 50 == 0 or a < 200:
                assert np.abs(d*t-C@k-(v-(W*way).sum(1))).max() < 1e-6*(1+t) and (way[:, P] <= (1+dp*(tau+h))[:, P]+1e-6).all() and v.max() <= 1+1e-9
                l = np.log(t/t0); B1 = t0*abs(fs)+2*X*l+(E*((1+dp*h)/t0+dp*l)).sum(); D = f(k/t)-fs; w1 = max(w1, t*D/B1); assert t*D <= B1
                B = 2*X+(E*dp).sum(); w2 = max(w2, t*np.sum((A@(k/t-x))**2)/2/B); assert w2 <= 1
            j = int(t > 1500); hi[j] = max(hi[j], np.linalg.norm(k-t*x))
        print(m, n, 'h max d = %.1f, longest mean arrival time %.1f, max t|x-x*|: t <= 1500: %.2f, later: %.2f' % (c, tau.max(), *hi), flush=True)
print('largest value / bound: Theorem 1 %.4f, Theorem 2 %.4f' % (w1, w2))
