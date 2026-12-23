"""Check formulas and inequalities used in PROOF_ALL.md for k from 1 to d, and
follow absolute-value students by small Euler steps for k = 1, d/2 and d.

The constants P and C of the theorem are not tested: the sizes here are far too small.
"""
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[key] = "1"
from itertools import product
import numpy as np
from check_global import even, polar, close

delta, bstar = np.pi - 3, np.pi/2 - 1
beta = delta/2
J = lambda x: np.sqrt(1 - np.minimum(x*x, 1)) + x*np.arcsin(np.clip(x, -1, 1)) - 1
H = lambda x: J(x) - x*x/2
dH = lambda x: np.arcsin(np.clip(x, -1, 1)) - x


def G(x):
    return np.where(np.abs(x) < 1e-3, x*x/6, dH(x)/np.where(x == 0, 1, x))


def scalar_bounds():
    x = np.linspace(.01, 1, 100001)
    assert np.all(H(x) >= -1e-15) and np.all(H(x) <= beta*x**4 + 1e-14)
    assert np.all(G(x) >= x*x/6 - 1e-12) and np.all(G(x) <= bstar*x*x + 1e-12)
    close(H(1.), beta)
    # A cap contracts before its axis is learned (Lemmas 8 and 12).
    series = lambda q: q/6 + 3*q**2/40 + 5*q**3/112 + 35*q**4/1152
    assert series(.9) <= G(np.sqrt(.9))
    assert .9*series(.9) - .1*bstar - .101 - .1*delta > .05
    # Barrier constants of Lemmas 4 and 17, and the mass comparison of Lemma 16.
    assert delta/4 < .036 and delta/4 < .051
    assert 9 - .18*22 - (1 - .36)*delta*15 > 3
    assert 9 - .181*22 - (1 - .362)*delta*15 > 3.6
    assert np.all(H(np.sqrt(np.linspace(0, .9, 1001))) <= .81*beta + 1e-14)
    print("scalar bounds and barrier constants passed")


def cloud(rng, k, d, mass):
    """Rows symmetric under all sign changes and cyclic shifts of the complement."""
    signs = np.array(list(product([-1, 1], repeat=d)))
    z = []
    for _ in range(2):
        q = rng.normal(size=d)*rng.uniform(.3, 2, size=d)
        shifts = [np.r_[q[:k], np.roll(q[k:], s)] for s in range(max(1, d-k))]
        z += [signs*p for p in shifts]
    z = np.vstack(z)
    return z*np.sqrt(mass)/np.linalg.norm(z)


def field_and_rates(rng):
    d = 7
    for k in (1, 2, 4, 6, 7):
        T = np.eye(d)[:k]
        for mass in (.1*k, k, 3*k):
            z = cloud(rng, k, d, mass)
            a = rng.uniform(0, 1.1, size=k)
            axes = np.vstack([T*np.sqrt(a/2)[:, None], -T*np.sqrt(a/2)[:, None]])
            r, w = polar(z)
            b = r @ w[:, :k]**2
            c = r @ w[:, -1]**2 if d > k else 0.
            X, S = a + b, r.sum() + a.sum()
            l = 2*(k - S)
            close(S, X.sum() + (d-k)*c)
            u = rng.normal(size=(5, d)); u /= np.linalg.norm(u, axis=1)[:, None]
            P = u @ w.T
            V, gV = H(P) @ r, (dH(P)*r) @ w
            # Potential from the kernel against its closed form.
            direct = ((1 + J(P)) @ r + (1 + J(u[:, :k])) @ a - (1 + J(u[:, :k])).sum(1))
            ut = u[:, :k]
            formula = (-l/2 + .5*(ut**2 @ (X-1)) + .5*c*(u[:, k:]**2).sum(1)
                       - H(ut) @ (1-a) + V)
            close(direct, formula)
            # Coordinate rates (3) against the exact gradient flow of the rows.
            rows = np.vstack([z, axes, 1e-7*u])
            _, grad = even(rows, T)
            zt, vt = rows[-5:], -grad[-5:]
            R = (G(ut)*(1-a) - gV[:, :k]/ut
                 + ((2*H(ut) - ut*dH(ut)) @ (1-a))[:, None]
                 + (-2*V + (u*gV).sum(1))[:, None])
            close(vt[:, :k]/zt[:, :k], l + 1 - X + R, 1e-6)
            # V is nonnegative and dominated by its radial derivative.
            assert np.all(V >= -1e-12) and np.all(V <= (u*gV).sum(1) + 1e-12)
            # Mass inequality for the symmetric law without separate axes.
            S0 = r.sum(); _, g0 = even(z, T)
            dS = -2*(z*g0).sum()
            assert 4*S0*(k - np.pi/2*S0) - 1e-8 <= dS <= 4*S0*(k + bstar - S0) + 1e-8
    print("field formula, coordinate rates and mass inequality passed for k = 1, 2, 4, 6, 7 of d = 7")


def follow(rng, k, d, m, end):
    T = np.eye(d)[:k]
    z = rng.normal(size=(m, d))/np.sqrt(m*d)
    top = (z[:, :k]**2).max(0)
    hit, t, previous = np.full(k, np.inf), 0., np.inf
    while t < end:
        E, g = even(z, T)
        assert E <= previous + 1e-10, "loss increased"
        previous = E
        r, u = polar(z)
        near = (r[:, None]*(u[:, :k]**2 > .9)).sum(0)
        hit[(near > .1) & np.isinf(hit)] = t
        dt = min(.02, .1/max(1., np.abs(g).max()*np.sqrt(m)/4, k))
        z -= dt*g
        t += dt
    assert np.all(np.isfinite(hit)), "a teacher direction was not learned"
    rank = lambda v: np.argsort(np.argsort(v))
    corr = np.corrcoef(rank(-top), rank(hit))[0, 1] if k > 2 else np.nan
    print(f"k={k:3d} d={d:3d} m={m:4d}  loss at t={end:g}: {previous/k:.2e} per teacher, "
          f"arrivals {hit.min():.2f} to {hit.max():.2f}, rank correlation {corr:.2f}")
    assert previous/k < 2e-2


if __name__ == "__main__":
    rng = np.random.default_rng(11)
    scalar_bounds()
    field_and_rates(rng)
    for k in (1, 6, 12):
        follow(rng, k, 12, 400, 60.)
