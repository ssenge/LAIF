"""Checks for the noise-growth theorem: (i) the stochastic growth rate of B_t = Bbar o exp(s Z_t) (log-mean-zero,
i.i.d. noise) exceeds log rho(Bbar) for non-scalar noise and equals it for scalar noise; (ii) it agrees with the
second-order value log lambda + s^2 E[Var_w Z]/2 for small s; (iii) convexity in s along a grid (common random numbers).
Models: linearized stochastic LPA at the deterministic critical birth rate, and random 4-stage matrices."""
import numpy as np
def growth(Bb, Zs, s):
    x = np.ones(len(Bb))/len(Bb); acc = 0.0
    for Z in Zs:
        x = (Bb*np.exp(s*Z)) @ x; n = x.sum(); acc += np.log(n); x /= n
    return acc/len(Zs)
def perron(Bb):
    ev, U = np.linalg.eig(Bb); k = np.argmax(ev.real); u = abs(U[:, k].real)
    ev2, V = np.linalg.eig(Bb.T); v = abs(V[:, np.argmax(ev2.real)].real); v /= v @ u
    return ev[k].real, u, v
def second(Bb, Zs):
    lam, u, v = perron(Bb); W = np.outer(v, u)*Bb/lam
    m = np.einsum('ij,tij->t', W, Zs); return 0.5*np.mean(np.einsum('ij,tij->t', W, Zs**2) - m**2)
rng = np.random.default_rng(7); T = 200000
mul, mua = 0.5, 0.3
Bb = np.array([[0, 0, mua/(1 - mul)], [1 - mul, 0, 0], [0, 1, 1 - mua]]); mask = Bb > 0
z = rng.uniform(-1, 1, (T, 2))*np.sqrt(3)
for label, Zs in [("scalar", np.repeat(z[:, :1, None], 9, 1).reshape(T, 3, 3)*mask),
                  ("larvae and adults independent", None)]:
    if Zs is None:
        Zs = np.zeros((T, 3, 3)); Zs[:, 0, 2] = z[:, 0]; Zs[:, 2, :] = z[:, 1:2]; Zs *= mask
    gs = [growth(Bb, Zs, s) for s in [0.0, 0.1, 0.2, 0.3]]
    c2 = second(Bb, Zs)
    print(label, [f"{g:+.5f}" for g in gs], f"second-order coeff {c2:.4f}")
    assert abs(gs[0]) < 1e-4   # O(1/T) transient from the start vector
    if label == "scalar":
        assert all(abs(g - s*z[:, 0].mean()) < 1e-4 for g, s in zip(gs, [0, .1, .2, .3]))
    else:
        assert all(g > 0 for g in gs[1:]) and abs(gs[1]/(0.1**2*c2) - 1) < 0.15
        assert all(gs[i - 1] - 2*gs[i] + gs[i + 1] > -1e-5 for i in [1, 2])   # convex on the grid
for trial in range(5):
    Bb = rng.uniform(0, 1, (4, 4))*(rng.uniform(size=(4, 4)) < 0.6) + np.eye(4)*0.1; Bb[0, 3] += 0.5; Bb[3, 2] += 0.5
    Bb[2, 1] += .5; Bb[1, 0] += .5
    Zs = rng.standard_normal((40000, 4, 4))*(Bb > 0)
    lam = perron(Bb)[0]; g = growth(Bb, Zs, 0.5) - np.log(lam); c2 = second(Bb, Zs)
    print(f"random 4-stage: gamma - log lambda = {g:+.4f} at s = 0.5, second-order {0.25*c2:.4f}")
    assert g > 0
# stationary, 1-dependent noise that telescopes: growth rate stays at log lambda (independence in time is needed)
mul, mua = 0.5, 0.3; Bb = np.array([[0, 0, mua/(1 - mul)], [1 - mul, 0, 0], [0, 1, 1 - mua]])
al, be = rng.uniform(-1, 1, 100001), rng.uniform(-1, 1, 100001)
Zs = np.zeros((100000, 3, 3)); Zs[:, 2, :] = (al[1:] - al[:-1])[:, None]; Zs[:, 1, 0] = al[1:] - be[:-1]
Zs[:, 0, 2] = be[1:] - al[:-1]; Zs *= Bb > 0
g = growth(Bb, Zs, 1.0); print(f"telescoping stationary noise: gamma = {g:+.6f}"); assert abs(g) < 1e-3
print("all checks passed")
