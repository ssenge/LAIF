"""Two-latent worlds: which rotation do the criteria pick? Exact thresholds, then Jacobians estimated from samples."""
import numpy as np

T = np.linspace(-np.pi / 4, np.pi / 4, 1801)          # up to signed permutations this is every rotation of the plane
ROT = np.array([[[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]] for t in T])


def criteria(D):
    """D: anchors x observed x 2, in true coordinates. Returns the angle in degrees picked by each criterion."""
    W = np.einsum('ark,tki->tari', D, ROT)
    vals = {'l1': np.abs(W).mean(1).sum((1, 2)), 'rms': np.sqrt((W ** 2).mean(1)).sum((1, 2)), 'sd': W.std(1).sum((1, 2))}
    return {k: abs(np.degrees(T[v.argmin()])) for k, v in vals.items()}


def signs(rho, s, lin):                               # s rows |z1| + rho|z2|, linear rows lin = [(c1, c2), ...]
    return np.array([[(e1, rho * e2)] * s + lin for e1 in (1, -1) for e2 in (1, -1)], float)


def relu(s, lin):                                     # s rows relu(z1) + relu(z2)
    return np.array([[(a, b)] * s + lin for a in (0, 1) for b in (0, 1)], float)


def commutator(D):
    G = np.einsum('ark,arl->rkl', D, D) / len(D)
    return max(np.linalg.norm(A @ B - B @ A, 2) for A in G for B in G)


# Theorem 1: threshold and angle
for rho in (1, .7, .4, .1):
    r = np.sqrt(1 + rho ** 2)
    B = 10 * (1 + rho) * (r - 1) / (1 + rho - r)      # ten shared rows
    for f in (.98, 1.02):
        got = criteria(signs(rho, 10, [(B / f / 2, 0), (0, B / f / 2)]))
        want = 0 if f < 1 else np.degrees(np.arctan(rho))
        print(f'Theorem 1 rho={rho} at {f} of the threshold: l1 {got["l1"]:.2f} (formula {want:.2f}), rms {got["rms"]:.2f}')
        assert abs(got['l1'] - want) < .06 and got['rms'] < 1e-9
# Proposition 5: rms fails for s > 8.5957 B, l1 does not; sd is blind here, the distinct rows are linear
k = (np.sqrt(2) - 1) / (np.sqrt(2) - (np.sqrt(1.5) + np.sqrt(.5)) / np.sqrt(2))
print(f'Proposition 5 factor {k:.5f}')
for f in (.98, 1.02):
    got = criteria(relu(20, [(10 / k / f, 0), (0, 10 / k / f)]))
    print('  ', f, got)
    assert got['l1'] < 1e-9 and abs(got['rms'] - (0 if f < 1 else 45)) < 1e-9
# commuting second moments
assert commutator(signs(.7, 3, [(1, 0), (0, 1)])) < 1e-12 < .1 < commutator(relu(3, [(1, 0), (0, 1)]))
# Theorem 2, random diagonal tables, d = 2..5
rng = np.random.default_rng(0)
for _ in range(5000):
    d = rng.integers(2, 6)
    g = rng.exponential(size=(4, d)) * (rng.random((4, d)) < .6)
    Q = np.linalg.qr(rng.normal(size=(d, d)))[0]
    assert np.sqrt(g @ Q ** 2).sum() >= np.sqrt(g).sum() - 1e-12


def estimated(x, z, m=200, k=40, ridge=1e-3):
    """Local ridge fits of x on h at m anchors, h = Qz for a random rotation Q, returned in true coordinates."""
    Q = np.linalg.qr(rng.normal(size=(2, 2)))[0]
    h, out = z @ Q.T, []
    for a in rng.choice(len(h), m, replace=False):
        i = np.argpartition(((h - h[a]) ** 2).sum(1), k)[:k]
        H, X = h[i] - h[i].mean(0), x[i] - x[i].mean(0)
        out.append(np.linalg.solve(H.T @ H + ridge * np.eye(2), H.T @ X).T @ Q)
    return np.array(out)


print('Estimated Jacobians, 5000 samples, 200 anchors, 5 repetitions: median angle to the truth in degrees')
worlds = {
    f'{n}, {s} shared, {b} f(z1), 1 + 1 linear': (f, s, b) for n, f in
    (('abs', np.abs), ('relu', lambda u: np.maximum(u, 0)), ('square', np.square), ('tanh(2z)', lambda u: np.tanh(2 * u))) for s, b in ((5, 5), (20, 5), (20, 1), (20, 0))}
for name, (f, s, b) in worlds.items():
    res = []
    for _ in range(5):
        z = rng.normal(size=(5000, 2))
        x = np.hstack([np.repeat(f(z).sum(1, keepdims=True), s, 1), np.repeat(f(z[:, :1]), b, 1), z])
        x += .01 * rng.normal(size=x.shape)
        res.append(criteria(estimated(x, z)))
    print(f'  {name:42s}', {c: round(float(np.median([r[c] for r in res])), 2) for c in ('l1', 'rms', 'sd')})
