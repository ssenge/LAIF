"""Free product algebra of N reflections: polynomials as dict {word tuple: complex}."""
import itertools, numpy as np

def red(w):
    s = []
    for x in w:
        if s and s[-1] == x: s.pop()
        else: s.append(x)
    return tuple(s)

def words(N, d):
    out = [()]
    for L in range(1, d + 1):
        for w in itertools.product(range(1, N + 1), repeat=L):
            if all(w[i] != w[i + 1] for i in range(L - 1)): out.append(w)
    return out

def mul(P, Q):
    R = {}
    for u, a in P.items():
        for v, b in Q.items():
            w = red(u + v); R[w] = R.get(w, 0) + a * b
    return R

def adj(P): return {tuple(reversed(w)): np.conj(a) for w, a in P.items()}
def deg(P): return max((len(w) for w, a in P.items() if abs(a) > 1e-12), default=0)

def evalP(P, Xs):
    n = Xs[0].shape[0]; out = np.zeros((n, n), complex)
    for w, a in P.items():
        m = np.eye(n, dtype=complex)
        for x in w: m = m @ Xs[x - 1]
        out += a * m
    return out

def refl2(theta):
    Z = np.diag([1., -1.]).astype(complex); X = np.array([[0, 1], [1, 0]], complex)
    return [Z, np.cos(theta) * Z + np.sin(theta) * X]

def norm_ref_N2(P, grid=4001):
    """sup over irreps of D_infty: 1-dim (+-1,+-1) and 2-dim rotations theta in [0,pi] (proved exact for N=2; irreps of Z2*Z2)."""
    best = 0
    for e1 in (1, -1):
        for e2 in (1, -1):
            best = max(best, abs(evalP(P, [np.array([[e1]], complex), np.array([[e2]], complex)])[0, 0]))
    f = lambda th: np.linalg.norm(evalP(P, refl2(th)), 2)
    ths = np.linspace(0, np.pi, grid); vals = [f(t) for t in ths]
    i = int(np.argmax(vals)); best = max(best, vals[i])
    from scipy.optimize import minimize_scalar
    r = minimize_scalar(lambda t: -f(t), bounds=(ths[max(i - 1, 0)], ths[min(i + 1, grid - 1)]), method='bounded', options={'xatol': 1e-12})
    return max(best, -r.fun)
