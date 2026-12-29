"""Numerical only: (3,2), joint optimum minus the optimum over measurements with positive partial transpose
(a class containing all separable ones), divided by s^4. Needs cvxpy with the solver Clarabel."""
import itertools as it, numpy as np, cvxpy as cp
A = list(it.permutations(range(3))); T = np.arange(81).reshape(3, 3, 3, 3).transpose(0, 3, 2, 1).ravel()
for s in (.1, .2, .4):
    w, v = np.linalg.eigh((1-s)*np.eye(3)+s); psi = (v*np.sqrt(w))@v.T        # columns psi_i, permuted by permutation matrices
    G = np.array([[s**sum(x != y for x, y in zip(a[:2], b[:2])) for b in A] for a in A]); joint = np.sqrt(np.linalg.eigvalsh(G)).sum()**2/36
    E = cp.Variable((9, 9), symmetric=True); phi = np.kron(psi[:, 0], psi[:, 1])
    U = [np.kron(P, P) for P in (np.eye(3)[list(p)] for p in A)]               # one operator E, the others are its images
    Et = cp.reshape(cp.vec(E, order='C')[T], (9, 9), order='C')
    pr = cp.Problem(cp.Maximize(phi@E@phi), [E >> 0, (Et+Et.T)/2 >> 0, sum(u@E@u.T for u in U) == np.eye(9)])
    pr.solve(solver=cp.CLARABEL); gap = joint-pr.value
    assert gap > 0; print("s=%.1f joint %.8f gap %.3e gap/s^4 %.3f %s" % (s, joint, gap, gap/s**4, pr.status))
