"""Sanity check of the theorem on random non-quadratic functions (floating point, not a proof).
f = mx/2|x|^2 - my/2|y|^2 + x'By + sum_i w_i H(p_i'x+r_i'y) - C/2|y|^2, H = Huber function with curvature 1 on [-h_i,h_i].
H is not twice differentiable; the saddle point is 0. Asserts V_{k+1} <= (1-r/6)V_k, V_k >= 3/8 N_k, V_0 <= 5/4 N_0 and inequality (1)."""
import numpy as np
rng = np.random.default_rng(0); worst = 0
sn = lambda A: np.linalg.norm(A, 2)
for trial in range(300):
    m, n, K = rng.integers(1, 5, 2).tolist() + [6]
    mx, my = 10.0 ** rng.uniform(-3, 0, 2)
    P, R = rng.normal(size=(K, m)), rng.normal(size=(K, n)); wt = rng.uniform(0, 1, K); h = 10.0 ** rng.uniform(-3, 1, K)
    B = rng.normal(size=(m, n)); Pw, Rw = P * wt[:, None] ** .5, R * wt[:, None] ** .5
    C = sn(Rw) ** 2; Lx, Ly, Lxy = mx + sn(Pw) ** 2, my + C, sn(B) + sn(Pw) * sn(Rw)
    def H(t): return np.where(abs(t) <= h, t * t / 2, h * abs(t) - h * h / 2)
    f = lambda x, y: mx/2*x@x - (my+C)/2*y@y + x@B@y + wt @ H(P@x + R@y)
    gx = lambda x, y: mx*x + B@y + P.T @ (wt * np.clip(P@x + R@y, -h, h))
    gy = lambda x, y: -(my+C)*y + B.T@x + R.T @ (wt * np.clip(P@x + R@y, -h, h))
    kx, ky, kxy = Lx/mx, Ly/my, Lxy/(mx*my)**.5
    t = min(1/(4*kx), 1/(4*ky), 1/(4*kxy), 1/(kxy*(8*max(kx, ky))**.25)); a, b, r = t/mx, t/my, t
    x, y = rng.normal(size=m), rng.normal(size=n); o, q = np.zeros(m), np.zeros(n)
    X = lambda p, z, y: f(p, y) - f(z, y) - gx(z, y) @ (p - z)
    Y = lambda p, z, x: -f(x, p) + f(x, z) + gy(x, z) @ (p - z)
    def step(x, y): x1 = x - a*gx(x, y); return x1, y + b*gy(x1, y)
    def V(x, y):
        x1, y1 = step(x, y); v, u = x1 - x, y1 - y
        M = f(x1, y1) - f(x, y1) - f(x1, y) + f(x, y)
        return x@x/(2*a) + y@y/(2*b) - f(x, y)/2 + v@v/a + u@u/b - M - X(x1, x, y) - Y(y1, y, x1) - b*b*Ly*Lxy**2*(v@v)
    N = lambda x, y: x@x/a + y@y/b
    v0 = V(x, y); assert v0 <= 1.25*N(x, y)*(1+1e-9)
    for k in range(400):
        x1, y1 = step(x, y); v1 = V(x1, y1); tol = 1e-9*v0
        assert v0 >= .375*N(x, y)*(1-1e-9) and v1 <= (1 - r/6)*v0 + tol, (trial, k)
        assert v1 - v0 <= -63/64*(X(o, x, y) + Y(q, y, x1)) - mx/4*x1@x1 - my/4*y@y + tol, (trial, k)
        worst = max(worst, (v1/v0 - 1)/r); x, y, v0 = x1, y1, v1
print('300 random functions, 400 steps each: all inequalities hold; largest (V_{k+1}/V_k-1)/r =', worst)
