"""Check the Gaussian kernel, even and joint gradients, and identities (2)
and (5) on a symmetrized law. Print time and population loss for Euler
steps of a Gaussian-initialized ReLU network with a learned linear term.
"""
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"

from itertools import product
import numpy as np

mu2 = 2 / np.pi
beta = np.pi/2 - 1


def kernel(q):
    q = np.clip(q, -1, 1)
    return np.sqrt(1-q*q) + q*np.arcsin(q)


def polar(z):
    length = np.linalg.norm(z, axis=1)
    u = z / np.where(length == 0, 1, length)[:, None]
    return length**2, u


def even(z, teachers):
    r, u = polar(z)
    v = np.vstack((u, teachers))
    weights = np.r_[r, -np.ones(len(teachers))]
    q = np.clip(v @ v.T, -1, 1)
    np.fill_diagonal(q, 1.)
    arcs = np.arcsin(q)
    roots = np.sqrt(1-q*q)
    h = (roots+q*arcs) @ weights
    # Raw derivative in w followed by the Jacobian of w = |z| z.
    raw = (roots[:len(z)] @ weights)[:, None]*u + (arcs[:len(z)]*weights) @ v
    grad = np.sqrt(r)[:, None]*(raw + h[:len(z), None]*u)
    return .5*(weights @ h), grad


def model(z, teachers, y=None):
    # y = b - b_star. Return original half MSE and its gradients.
    energy, grad = even(z, teachers)
    if y is None:
        return mu2*energy, mu2*grad, None
    r, u = polar(z)
    odd = y + .5*(r @ u - teachers.sum(axis=0))
    extra = .5*np.sqrt(r)[:, None]*(odd + (u @ odd)[:, None]*u)
    return mu2*energy/4 + .5*(odd @ odd), mu2*grad/4 + extra, odd


def close(a, b, tol=2e-8):
    np.testing.assert_allclose(a, b, rtol=tol, atol=tol)


def check_kernel():
    angles = 2*np.pi*np.arange(131072)/131072
    for theta in np.linspace(0, np.pi, 23):
        quadrature = 2*np.mean(np.abs(np.cos(angles)*np.cos(angles-theta)))/mu2
        close(quadrature, kernel(np.cos(theta)), 2e-9)
    print("kernel quadrature passed")


def check_gradients(rng):
    for k, d in [(1, 1), (1, 3), (2, 2), (3, 4), (2, 6)]:
        teachers = np.eye(d)[:k]
        z = rng.normal(size=(6, d))/3
        z[0] = 0.
        for y in [None, rng.normal(size=d), teachers.sum(axis=0)/2]:
            _, gz, gy = model(z, teachers, y)
            for i in np.ndindex(z.shape):
                dz = np.zeros_like(z)
                dz[i] = 1e-6
                fd = (model(z+dz, teachers, y)[0]-model(z-dz, teachers, y)[0])/2e-6
                # At zero the odd map has a first-order finite difference error.
                close(fd, gz[i], 1e-5 if i[0] == 0 else 1e-7)
            if y is not None:
                for j, dy in enumerate(1e-6*np.eye(d)):
                    fd = (model(z, teachers, y+dy)[0]-model(z, teachers, y-dy)[0])/2e-6
                    close(fd, gy[j], 1e-7)
    print("absolute-value and joint ReLU gradients passed")


def check_law(rng):
    k, d = 2, 4
    teachers = np.eye(d)[:k]
    signs = np.array(list(product([-1, 1], repeat=d)))
    for mass in [.2, 2., 9.]:
        base = rng.normal(size=d)
        orbit = np.vstack([signs*base[list(p+q)] for p in [(0, 1), (1, 0)]
                           for q in [(2, 3), (3, 2)]])
        z = np.sqrt(mass)*orbit/np.linalg.norm(orbit)
        r, u = polar(z)
        S = r.sum()
        energy, grad = even(z, teachers)
        v = np.vstack([u, teachers])
        weights = np.r_[r, -np.ones(k)]
        dots = u @ v.T
        h = kernel(dots) @ weights
        h0 = kernel(teachers @ v.T) @ weights
        ambient = (np.arcsin(np.clip(dots, -1, 1))*weights) @ v
        tangent = ambient - (ambient*u).sum(axis=1)[:, None]*u
        step = 1e-6/max(1., np.linalg.norm(grad))
        plus, minus = z-step*grad, z+step*grad
        rp, up = polar(plus)
        rm, um = polar(minus)
        sp = (rp.sum()-rm.sum())/(2*step)
        ep = (even(plus, teachers)[0]-even(minus, teachers)[0])/(2*step)
        close((up-um)/(2*step), -tangent)
        close((rp-rm)/(2*step), -4*r*h)
        close(sp, -4*r @ h)
        close(2*energy, r @ h - h0.sum())
        close(ep, -r @ (4*h*h + (tangent**2).sum(axis=1)))
        x = r @ (kernel(u[:, :k])-1).sum(axis=1)/S
        close(h0, (S/k)*(k+x)-(k+beta))
        close(-h0, 2*energy/k+sp/(4*k))
        loss, gz, gy = model(z, teachers, teachers.sum(axis=0)/2)
        close(gy, 0.)
        close(loss, mu2*energy/4)
        close(gz, mu2*grad/4)
    print("symmetrized law (2), (5) and odd cancellation passed")


def simulate(rng):
    k, d, m, S0 = 2, 4, 200, 2.
    teachers = np.eye(d)[:k]
    z = rng.normal(size=(m, d))*np.sqrt(S0/(m*d))
    y = teachers.sum(axis=0)/2
    dt = .05
    print("ReLU   time      half MSE")
    previous = np.inf
    for i in range(1001):
        loss, gz, gy = model(z, teachers, y)
        if i % 100 == 0:
            print(f"{i*dt:11.2f}   {loss:.10g}")
        if not (0 <= loss <= previous+1e-12):
            raise ArithmeticError("unexpected loss")
        previous = loss
        if i < 1000:
            z -= dt*gz
            y -= dt*gy


if __name__ == "__main__":
    rng = np.random.default_rng(7801)
    check_kernel()
    check_gradients(rng)
    check_law(rng)
    simulate(rng)
