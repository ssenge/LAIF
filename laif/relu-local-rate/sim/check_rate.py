"""Check planar absolute-value losses and gradients, including a joint ReLU
directional difference. Report gradient-to-loss ratios for perturbed fits,
scaled loss and gradient for projected rows, and scaled loss along one
absolute-value gradient flow. Double precision, for directions separated well
above rounding."""
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from numpy.linalg import norm
from numpy.testing import assert_allclose
from scipy.integrate import solve_ivp

rng = np.random.default_rng(6609)


def raw_loss(w, v):
    # On a sector between successive zeros, g(x) = a.x. Integrate xx^T
    # over that sector and its antipode in the bisector basis.
    rows = np.vstack((w, v))
    cuts = np.sort(np.arctan2(rows[:, 0], -rows[:, 1]) % np.pi)
    width = np.diff(np.r_[cuts, cuts[0] + np.pi])
    mid = cuts + width / 2
    u = np.column_stack((np.cos(mid), np.sin(mid)))
    p = np.column_stack((-u[:, 1], u[:, 0]))
    sign = np.sign(u @ rows.T)
    a = sign @ np.vstack((w, -v))
    small = np.where(width < .01, width**3 * (1/6 - width**2/120 + width**4/5040),
                     width - np.sin(width))
    moment = ((width + np.sin(width))[:, None] * u * (a*u).sum(1)[:, None]
              + small[:, None] * p * (a*p).sum(1)[:, None]) / np.pi
    return (a*moment).sum()/2, sign[:, :len(w)].T @ moment


def evaluate(z, v):
    s = norm(z, axis=1, keepdims=True)
    u = np.divide(z, s, out=np.zeros_like(z), where=s > 0)
    loss, d = raw_loss(s*z, v)
    radial = (d*u).sum(1, keepdims=True)
    grad = s*(d + radial*u)
    g2 = norm(s*d)**2
    assert_allclose(norm(grad)**2, g2 + 3*norm(s*radial)**2, rtol=2e-12)
    assert np.sqrt(g2)*(1-1e-12) <= norm(grad) <= 2*np.sqrt(g2)*(1+1e-12)
    assert norm(grad[s[:, 0] == 0]) == 0
    return loss, grad


def differences():
    v, z = rng.normal(size=(3, 2)), rng.normal(size=(6, 2))
    w = norm(z, axis=1, keepdims=True)*z
    _, d = raw_loss(w, v)
    adjoint = np.array([(norm(x)*np.eye(2) + np.outer(x, x)/norm(x)) @ b
                        for x, b in zip(z, d)])
    assert_allclose(evaluate(z, v)[1], adjoint, atol=1e-12)
    for x, fun in ((w, raw_loss), (z, evaluate)):
        _, grad = fun(x, v)
        for h in np.eye(x.size).reshape(-1, *x.shape):
            fd = (fun(x+1e-5*h, v)[0] - fun(x-1e-5*h, v)[0])/2e-5
            assert_allclose(fd, (grad*h).sum(), rtol=2e-7, atol=2e-8)
    # ReLU, with b_* = 0. Integrate the odd residual by its covariance.
    b, db = rng.normal(size=(2, 2))
    dz = rng.normal(size=z.shape)
    beta = b + (w.sum(0)-v.sum(0))/2
    joint = adjoint/4 + (norm(z, axis=1, keepdims=True)*beta
                        + z*(z @ beta / norm(z, axis=1))[:, None])/2

    def relu(t):
        x = z + t*dz
        odd = b + t*db + ((norm(x, axis=1, keepdims=True)*x).sum(0)-v.sum(0))/2
        return evaluate(x, v)[0]/4 + odd @ odd/2

    assert_allclose((relu(1e-5)-relu(-1e-5))/2e-5, (joint*dz).sum()+beta @ db,
                    rtol=2e-7, atol=2e-8)


def stress():
    v = np.array([[1., 0.], [0., .8], [.3, -.4]])
    z = v / np.sqrt(norm(v, axis=1, keepdims=True))
    near = np.array([[1., 0.], [1., .05]])
    close_teacher = near * norm(near, axis=1, keepdims=True)
    ratios = {}
    for t in np.geomspace(.04, 1e-5, 9):
        split = np.vstack((z[1:], [1., t], [1., -t]))
        split[-2:] /= np.sqrt(2*norm(split[-1]))
        many = np.repeat(z, 64, axis=0)/8
        many += t*rng.normal(size=many.shape)/8
        for label, x, teacher in [
            ("split", split, v), ("wide", many, v),
            ("tilt", z + t*rng.normal(size=z.shape), v),
            ("outlier", np.vstack((-z, np.sqrt(t)*np.array([.6, .8]), [0, 0])), v),
            ("close", np.array([[1., t], [-1., -.05]]), close_teacher)]:
            loss, grad = evaluate(x, teacher)
            assert loss > 0
            ratios.setdefault(label, []).append(norm(grad)/loss**.75)
    for name, values in ratios.items():
        assert np.isfinite(values).all() and min(values) > .01
        print(f"{name:8}  ||grad L|| / L^0.75   {min(values):.6g} .. {max(values):.6g}")


def comparison(v):
    u = np.array([.6, .8])
    # At (1,0), J has orthogonal columns of lengths 2 and 1.
    cross = 2/np.pi * (u[1]*v[0] + np.arcsin(u[0])*u)
    a = cross / [2, 1]
    h = 1 - cross @ cross
    values = []
    for r in np.geomspace(.01, 1e-6, 9):
        loss, grad = evaluate(np.vstack((v[0]-r*a, np.sqrt(r)*u)), v)
        values.append([loss/r**2, norm(grad)/r**1.5])
    values = np.array(values)
    assert_allclose(values[:, 0], h/2, rtol=.05)
    assert np.all((values[:, 1] > h) & (values[:, 1] < 4))
    assert_allclose(values[:, 1], values[-1, 1], rtol=.05)
    print("projected   L/r^2 and ||grad L||/r^1.5")
    print("min", values.min(0), "max", values.max(0))


def flow(v):
    r0 = .02
    times = [0, 1, 10, 50, 100, 500, 2000, 10000]
    start = np.array([1., 0., 0., np.sqrt(r0)])

    def rhs(t, x):
        return -evaluate(x.reshape(2, 2), v)[1].ravel()

    path = solve_ivp(rhs, (0, times[-1]), start, method="Radau", t_eval=times,
                     rtol=2e-9, atol=1e-12)
    assert path.success and len(path.t) == len(times)
    losses = np.array([evaluate(x.reshape(2, 2), v)[0] for x in path.y.T])
    scaled = losses*(1/r0 + path.t)**2
    assert_allclose(scaled[0], .5)
    assert np.all(np.diff(losses) < 0) and np.all((.02 < scaled) & (scaled < .51))
    # For perpendicular rows, the squared projected norm is 1 - (2/pi)^2.
    assert_allclose(scaled[-1], 1/(32*(1-(2/np.pi)**2)), rtol=.03)
    print("     t      L(t) (1/r0 + t)^2")
    for t, value in zip(times, scaled):
        print(f"{t:6d}      {value:.9f}")


if __name__ == "__main__":
    differences()
    stress()
    teacher = np.array([[1., 0.]])
    comparison(teacher)
    flow(teacher)
