"""Deterministic finite checks for PROOF.md. Run with assertions enabled."""
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[key] = "1"

from itertools import product, combinations
import numpy as np

assert __debug__
rng = np.random.default_rng(335)
norm = np.linalg.norm


def close(x, y, tol=1e-8):
    assert norm(np.asarray(x) - y) < tol * (1 + norm(y)), (x, y)


def path(a, slots):
    out = np.eye(a.shape[1])
    for i in slots:
        out = a[i] @ out
    return out


def trace(a):
    return np.trace(path(a, range(len(a))))


def arc(p, i, j):
    return [(i + k) % p for k in range(1, (j - i) % p)]


def check_chart():
    nodes, weights = np.polynomial.legendre.leggauss(10)
    r, m = 2, 3
    for depth in (3, 5, 7):
        for tied in (False, True):
            lam = np.diag([4., 3.])
            target = np.diag([3. if tied else 2., 1., .5])
            w = np.tile(np.eye(r + m), (depth, 1, 1))
            w[-1, :r, :r] = lam
            w[:, r:, r:] *= .12
            w += .01 * rng.normal(size=w.shape)
            # Impose the tie slice by changing the last lower-left block.
            if tied:
                f = path(w, range(depth))
                prefix = path(w, range(depth - 1))
                w[-1, r, 1] -= (f[r, 1] + f[1, r]) / prefix[1, 1]
            f = np.eye(r + m)
            x = []
            for layer in w:
                beta = np.linalg.solve(layer[:r, :r], layer[:r, r:])
                schur = layer[r:, r:] - layer[r:, :r] @ beta
                slope = f[r:, :r] @ np.linalg.inv(f[:r, :r])
                x.append(schur @ np.linalg.inv(np.eye(m) + slope @ beta))
                f = layer @ f
            x = np.array(x)
            psi = path(x, range(depth))
            a, b, c = f[:r, :r] - lam, f[:r, r:], f[r:, :r]
            if tied:
                close(c[0, 1], -b[1, 0])
            chi = c @ np.linalg.solve(lam + a, b)
            close(f[r:, r:], psi + chi)
            # Evaluate the integrated fast quadratic form along the ray.
            vv = norm(a)**2 + norm(b)**2 + norm(c)**2
            fast = 0.
            for node, weight in zip(nodes, weights):
                u = (node + 1) / 2
                inv = np.linalg.inv(lam + u * a)
                z = inv @ b
                dz = -inv @ a @ z
                ddz = -2 * inv @ a @ dz
                val = u**2 * c @ z
                first = c @ (2*u*z + u**2*dz)
                second = c @ (2*z + 4*u*dz + u**2*ddz)
                fast += weight * (1-u) * (
                    vv + norm(first)**2 + np.sum((psi-target+val)*second))
            assert fast > 0
            arrows = x.copy()
            arrows[0] = x[0] @ (target - psi/2).T
            full = np.zeros_like(f)
            full[:r, :r], full[r:, r:] = lam, target
            close((norm(f-full)**2 - norm(target)**2)/2, fast/2-trace(arrows))
            keep = [1, depth-1] if depth == 3 else [1, 2, depth-2]
            compressed = np.array([path(arrows, arc(depth, keep[k-1], i)+[i])
                                   for k, i in enumerate(keep)])
            close(trace(compressed), trace(arrows))


def hessian(a):
    p, m, _ = a.shape
    out = np.zeros((p, m, m, p, m, m))
    for i, j in combinations(range(p), 2):
        left = path(a, arc(p, i, j))
        right = path(a, arc(p, j, i))
        block = np.einsum("da,bc->abcd", left, right)
        out[i, :, :, j] = block
        out[j, :, :, i] = block.transpose(2, 3, 0, 1)
    return out.reshape(a.size, a.size)


def check_blocks():
    for p in range(3, 8):
        a = rng.integers(-2, 3, size=(p, 2, 2)).astype(float)
        h = hessian(a)
        for i, j in product(range(a.size), repeat=2):
            u, v = np.eye(a.size)[[i, j]].reshape(2, *a.shape)
            close(h[i, j], trace(a+u+v)-trace(a+u)-trace(a+v)+trace(a))
        close(h, h.T)


def action(b, a):
    return b @ a - a @ np.roll(b, 1, axis=0)


def distance(matrix, vector):
    coeff = np.linalg.lstsq(matrix, vector, rcond=1e-10)[0]
    return norm(matrix @ coeff - vector)


def kernel(mat):
    _, sv, vt = np.linalg.svd(mat, full_matrices=False)
    return vt[sv < 1e-9].T


def check_noncancellation():
    # For p=5 the Hessian is cubic. Extract degrees one and two exactly
    # by parity, subtracting the pure cubic in the odd part.
    count = 0
    for mask in (1, 3, 5, 7, 21, 31):
        for randomize in (False, True):
            m = 3
            q = np.zeros((5, m, m))
            q[:, 0, 1] = [(mask >> i) & 1 for i in range(5)]
            y = np.zeros_like(q)
            y[:, 2, 2] = 1.
            if randomize:
                bases = np.array([np.linalg.qr(rng.normal(size=(m,m)))[0]
                                  for _ in range(5)])
                q = bases @ q @ np.roll(bases, 1, axis=0).transpose(0, 2, 1)
            close(q @ np.roll(q, 1, axis=0), np.zeros_like(q))
            close(hessian(q), np.zeros((q.size, q.size)))
            units = np.eye(q.size).reshape(q.size, *q.shape)
            linear = np.stack([((hessian(q+z)-hessian(q-z))/2-hessian(z)).ravel()
                               for z in units], axis=1)
            if randomize:
                rad = kernel(linear)
                y = (rad @ rng.normal(size=rad.shape[1])).reshape(q.shape)
            else:
                y += action(rng.normal(size=q.shape), q)
            close(linear @ y.ravel(), np.zeros(q.size**2))
            assert all(norm(v) > 1e-7 for a, v in zip(q, y) if norm(a) < 1e-9)
            # Y outside {B.Y + C.Q : B.Q=0} tests the symmetry obstruction.
            orbit = np.stack([action(b, q).ravel() for b in units], axis=1)
            stab = kernel(orbit)
            sy = np.stack([action(b.reshape(q.shape), y).ravel()
                           for b in stab.T], axis=1)
            assert distance(np.column_stack((orbit, sy)), y.ravel()) > 1e-7
            quadratic = (hessian(q+y)+hessian(q-y))/2-hessian(q)
            assert distance(linear, -quadratic.ravel()) > 1e-7
            z = rng.normal(size=q.shape)
            test = quadratic + (linear @ z.ravel()).reshape(quadratic.shape)
            eig = np.linalg.eigvalsh(test)
            assert eig[0] < -1e-7 and eig[-1] > 1e-7
            count += 1
    # A pure orbit tangent allows cancellation along an orbit curve.
    b = rng.normal(size=q.shape)
    tangent = action(b, q)
    second = action(b, tangent)/2
    close((hessian(q+tangent)+hessian(q-tangent))/2-hessian(q),
          -(linear @ second.ravel()).reshape(q.size, q.size))
    return count


def span(a):
    u, sv, _ = np.linalg.svd(a, full_matrices=False)
    return u[:, sv > 1e-8]


def check_projections():
    m = 5
    eye = np.eye(m)
    for length in range(1, 6):
        for _ in range(5):
            y = rng.normal(size=(length, m, m))
            images = [eye]
            for k in range(length):
                rank = m - k - 1 if k+1 < length else 0
                y[k] = span(rng.normal(size=(m, rank))) @ rng.normal(size=(rank, m))
                if k+1 == length:
                    u = images[-1]
                    y[k] = rng.normal(size=(m, m)) @ (eye - u @ u.T)
                images.append(span(y[k] @ images[-1]))
            assert images[-1].shape[1] == 0
            projections = [None] * (length+1)
            projections[-1] = np.zeros_like(eye)
            for k in reversed(range(length)):
                preimage = kernel(projections[k+1] @ y[k])
                u = images[k]
                _, _, vt = np.linalg.svd((eye-u@u.T) @ preimage, full_matrices=False)
                comp = preimage @ vt[:m-u.shape[1]].T
                basis = np.column_stack((u, comp))
                projections[k] = u @ np.linalg.inv(basis)[:u.shape[1]]
                close(projections[k] @ projections[k], projections[k])
                close(projections[k+1] @ y[k], y[k] @ projections[k])
            close(projections[0], eye)
            a = rng.normal(size=y.shape)
            total = np.zeros_like(eye)
            for k in range(length):
                part = a.copy()
                part[k] = a[k] @ projections[k] - projections[k+1] @ a[k]
                total += path(part, range(length))
            close(total, path(a, range(length)))


def check_patterns():
    # Diagonal supports 0, 1, 2. At variable slots an all-ones matrix
    # witnesses every possible connection without sign cancellation.
    counts = [0, 0]
    for p in range(3, 7):
        slots = range(p)
        for pattern in product(range(3), repeat=p):
            variable = (1, 1, 1, 1)
            fixed = [(int(v == 1), 0, 0, int(v == 2)) for v in pattern]

            def witness(changed):
                a, b, c, d = 1, 0, 0, 1
                for i in slots:
                    e, f, g, h = variable if i in changed else fixed[i]
                    a, b, c, d = e*a+f*c, e*b+f*d, g*a+h*c, g*b+h*d
                return a+d > 0

            def nonzero(run):
                return not run or (pattern[run[0]] != 0 and
                                   all(pattern[i] == pattern[run[0]] for i in run))

            degree = next(k for k in range(1, p+1)
                          if any(witness(v) for v in combinations(slots, k)))
            if degree < 3:
                continue
            cut = False
            for i, j in product(slots, repeat=2):
                if i == j:
                    continue
                left, right = arc(p, i, j), arc(p, j, i)
                test = (len(right) == degree-2 and nonzero(left)
                        and all(pattern[k] == 0 for k in right))
                # Independent check of the coefficient at the two omissions.
                if len(right) == degree-2 and all(pattern[k] == 0 for k in right):
                    assert test == witness([i, j]+right)
                cut |= test
            counts[int(cut)] += 1
            if degree >= p-1 or p <= 4:
                assert cut
            if p == 5 and pattern in ((0, 1, 0, 2, 0), (0, 1, 0, 1, 0)):
                assert not cut
    assert min(counts) > 0
    return counts


if __name__ == "__main__":
    check_chart()
    check_blocks()
    systems = check_noncancellation()
    check_projections()
    patterns = check_patterns()
    print("All checks passed.", systems, "systems. Patterns without/with cut", patterns)
