"""Finite-n illustration of PROOF.md (no part of a proof). Indicator kernel, d = 2, uniform points, one core.
Every nonlinear run satisfies the condition of Section 9: D = delta + max|b_ij|/2 < pi/2 on the edges."""
import numpy as np, scipy.sparse as sp
from scipy.spatial import cKDTree
rng = np.random.default_rng(1)


def flow(i, j, n, h, u, T, obs=None):
    """RK4 for u_i' = (n h^4)^-1 sum_j a_ij sin(u_j - u_i); (i, j) lists each edge once; u real, not reduced mod 2 pi."""
    m = len(i)
    B = sp.csr_matrix((np.r_[np.ones(m), -np.ones(m)], (np.tile(np.arange(m), 2), np.r_[j, i])), shape=(m, n))
    Bt = B.T.tocsr()
    A = lambda v: -(Bt @ np.sin(B @ v)) / (n * h**4)
    dt = 1 / (np.bincount(np.r_[i, j]).max() / (n * h**4))   # rates are at most twice the largest degree
    out = []
    for _ in range(int(np.ceil(T / dt))):
        if obs: out.append(obs(u))
        a = A(u); b = A(u + dt/2*a); c = A(u + dt/2*b); d = A(u + dt*c)
        u = u + dt/6*(a + 2*b + 2*c + d)
    return u, np.abs(A(u)).max(), dt, out


def edges(p, n):
    p = np.unique(np.sort(p % n, axis=1), axis=0)
    return p[p[:, 0] != p[:, 1]].T


# Projective plane RP^2 = S^2/+-1 (b_1 = 0, not simply connected), geodesic distance arccos|<x,y>|
def rp2(n, h):
    x = rng.normal(size=(n, 3)); x /= np.linalg.norm(x, axis=1)[:, None]
    i, j = edges(cKDTree(np.r_[x, -x]).query_pairs(2*np.sin(h/2), output_type='ndarray'), n)
    assert (np.arccos(np.minimum(1, abs((x[i]*x[j]).sum(1)))) < h + 1e-9).all()
    return x[:, 2]**2, i, j

n, h = 4000, .3
z2, i, j = rp2(n, h); q = z2 - 1/3
_, _, dt, o = flow(i, j, n, h, .5*q, 3, lambda v: v @ q)
rate = -np.log(o[-1]/o[0]) / (dt*(len(o) - 1))
print(f"RP2 n={n} h={h}: decay rate of z^2-1/3: {rate:.3f}, limit value 6 sigma p = {6*np.pi/8/(2*np.pi):.3f}")
assert abs(rate - .375) < .04

n, h = 5000, .2
z2, i, j = rp2(n, h)
for amp, delta in ((7, .8), (2, 1.3)):
    f = amp*z2; t = f + delta*rng.uniform(-1, 1, n); D = delta + abs(f[i] - f[j]).max()/2
    u, _, _, _ = flow(i, j, n, h, t, 40)
    print(f"RP2 n={n} h={h}, f=exp({amp}i z^2), noise {delta}: D={D:.2f}, spread of the lifted phases {np.ptp(t):.2f} -> "
          f"{np.ptp(u):.1e}, |limit - mean of initial lifts| {abs(u - t.mean()).max():.1e}")
    assert D < np.pi/2 and np.ptp(u) < 1e-4 and abs(u - t.mean()).max() < 1e-4

# Flat Klein bottle, (x,y) ~ (x+2pi,-y) ~ (x,y+2pi) (b_1 = 1), harmonic map Phi = x
tp, dev = 2*np.pi, []
for n, h in ((4000, .5), (12000, .4)):
    X = rng.uniform(0, tp, (n, 2)); Y = np.c_[X[:, 0] + tp, (-X[:, 1]) % tp]
    i, j = edges(cKDTree(np.r_[X, Y], boxsize=[2*tp, tp]).query_pairs(h, output_type='ndarray'), n)
    delta = 1.3; D = delta + h/2
    u, res, _, _ = flow(i, j, n, h, X[:, 0] + delta*rng.uniform(-1, 1, n), 700)
    z = np.exp(1j*(u - X[:, 0])); dev.append(abs(np.angle(z/z.mean())).max()); c = np.cos(u[i] - u[j]).min()
    print(f"Klein n={n} h={h}, class of x, noise {delta}: D={D:.2f}, residual {res:.1e}, |order parameter| "
          f"{abs(np.exp(1j*u).mean()):.3f}, max|u-Phi-c| {dev[-1]:.3f}, min cos on edges {c:.3f}")
    assert D < np.pi/2 and res < 1e-5 and c > .5 and abs(np.exp(1j*u).mean()) < .1
assert dev[1] < dev[0]
print("all checks passed")
