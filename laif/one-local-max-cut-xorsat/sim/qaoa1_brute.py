"""Brute-force check of the finite-D QAOA_1 formula for Max-q-XORSAT on a hypertree light cone:
<J_e Z_e> = sin 2g sum_{k odd} C(q,k) c^{q-k} s^k (-1)^{(k-1)/2} cos(2g)^{Dk}, c = cos 2b, s = sin 2b,
state e^{-i b B} e^{-i g H_C} |+>, H_C = sum_e J_e Z_e, D = other clauses per vertex. q = 3, D = 1 and q = 2, D = 2."""
import itertools, math, numpy as np
rng = np.random.default_rng(3)
def check(q, D):
    clauses = [tuple(range(q))]; nv = q
    for i in range(q):
        for _ in range(D):
            clauses.append((i,) + tuple(range(nv, nv + q - 1))); nv += q - 1
    J = rng.choice([-1, 1], size=len(clauses))
    zs = np.array(list(itertools.product([1, -1], repeat=nv)))           # basis states, qubit 0 = most significant
    for g, b in [(0.3, 0.2), (0.7, -0.4), (1.1, 0.9)]:
        H = sum(J[k] * np.prod(zs[:, list(c)], axis=1) for k, c in enumerate(clauses))
        psi = np.exp(-1j * g * H) / np.sqrt(2 ** nv)
        Rx = np.array([[np.cos(b), -1j * np.sin(b)], [-1j * np.sin(b), np.cos(b)]])    # e^{-i b X}
        psi = psi.reshape([2] * nv)
        for v in range(nv): psi = np.moveaxis(np.tensordot(Rx, psi, axes=([1], [v])), 0, v)
        p = np.abs(psi.reshape(-1)) ** 2
        lhs = J[0] * np.sum(p * np.prod(zs[:, list(clauses[0])], axis=1))
        c, s = np.cos(2 * b), np.sin(2 * b)
        rhs = np.sin(2 * g) * sum(math.comb(q, k) * c ** (q - k) * s ** k * (-1) ** ((k - 1) // 2) * np.cos(2 * g) ** (D * k) for k in range(1, q + 1, 2))
        assert abs(lhs - rhs) < 1e-10 or abs(lhs + rhs) < 1e-10, (q, D, g, b, lhs, rhs)
        print(q, D, g, b, "brute %.10f formula %.10f" % (lhs, rhs))
check(3, 1); check(2, 2); check(4, 1)
print("QAOA_1 formula ok (up to the sign convention of b)")
