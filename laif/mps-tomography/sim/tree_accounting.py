"""M1 sketch checks: tree compression of an MPS with infidelity accounting.

(1) Block lemma. rho of rank <= r, any state sigma, eta = 1 - F(rho, sigma)^2 (root fidelity F).
    The top-r eigenprojector P of sigma has tr(P rho) >= 1 - 4 eta, and also tr(P rho) >= 1 - 2 ||sigma - rho||_1.
(2) Tree accounting. Merge blocks pairwise over log2(n) rounds. In each round, post-select psi on the
    product of the previous round's block supports, and for every block replace the true block marginal
    by a perturbed estimate sigma_j; keep its top-r eigenvectors (r = D^#cuts). Then the final rank-1
    output psi_hat has 1 - |<psi|psi_hat>|^2 <= 4 * sum_j eta_j (nested projectors, telescoping losses).
Run: python -I tree_accounting.py   (one core, under a minute)
"""
import numpy as np

rng = np.random.default_rng(20261208)


def fid(rho, sig):
    w, v = np.linalg.eigh(rho)
    s = (v * np.sqrt(np.clip(w, 0, None))) @ v.conj().T
    return np.sqrt(np.clip(np.linalg.eigvalsh(s @ sig @ s), 0, None)).sum()


def rand_state(dim, rank):
    g = rng.standard_normal((dim, rank)) + 1j * rng.standard_normal((dim, rank))
    r = g @ np.diag(rng.random(rank) ** 3) @ g.conj().T
    return r / np.trace(r).real


def perturb(rho, s):
    h = rng.standard_normal(rho.shape) + 1j * rng.standard_normal(rho.shape)
    w, v = np.linalg.eigh(rho + s * (h + h.conj().T) / 2)
    sig = (v * np.clip(w, 0, None)) @ v.conj().T
    return sig / np.trace(sig).real


def top(sig, r):
    w, v = np.linalg.eigh(sig)
    return v[:, ::-1][:, :r]


# (1) block lemma, including small eigenvalues near the noise level (no gap assumption)
worst1 = worst1t = 0.0
for _ in range(3000):
    dim = int(rng.integers(2, 12)); r = int(rng.integers(1, dim + 1))
    rho = rand_state(dim, r)
    sig = perturb(rho, 10 ** rng.uniform(-4, -0.5))
    eta = 1 - fid(rho, sig) ** 2
    P = top(sig, r)
    loss = 1 - np.trace(P.conj().T @ rho @ P).real
    assert loss <= 4 * max(eta, 0) + 1e-7, (loss, eta)  # 1e-7: eigen/sqrt rounding
    tau = np.abs(np.linalg.eigvalsh(sig - rho)).sum()
    assert loss <= 2 * tau + 1e-9, (loss, tau)
    worst1t = max(worst1t, loss / tau) if tau > 1e-6 else worst1t
    if eta > 1e-6:
        worst1 = max(worst1, loss / eta)


# (2) tree accounting on random MPS
def rand_mps(n, D, q=2):
    psi = np.ones((1, 1), complex)  # (prefix, bond)
    for i in range(n):
        dl = psi.shape[1]; dr = 1 if i == n - 1 else D
        A = rng.standard_normal((dl, q, dr)) + 1j * rng.standard_normal((dl, q, dr))
        psi = np.einsum('pa,asb->psb', psi, A).reshape(-1, dr)
    v = psi.reshape(-1)
    return v / np.linalg.norm(v)


def run(n, D, s, q=2):
    psi = rand_mps(n, D, q)
    # blocks: list of (start, length, W) with W an isometry from compressed coords to the block's full space
    blocks = [(i, 1, np.eye(q)) for i in range(n)]
    etas = []
    while True:
        # product projector of the current round's supports, applied to psi (tensor form, sites in order)
        def project(vec, blks):
            t = vec.reshape([q] * n)
            for (a, L, W) in blks:
                P = W @ W.conj().T
                t = np.moveaxis(t, list(range(a, a + L)), list(range(L)))
                sh = t.shape
                t = (P @ t.reshape(q ** L, -1)).reshape(sh)
                t = np.moveaxis(t, list(range(L)), list(range(a, a + L)))
            return t.reshape(-1)
        if len(blocks) == 1:
            break
        phi = project(psi, blocks)
        phi = phi / np.linalg.norm(phi)
        new = []
        for k in range(0, len(blocks), 2):
            if k + 1 == len(blocks):
                new.append(blocks[k]); continue
            (a, L1, W1), (_, L2, W2) = blocks[k], blocks[k + 1]
            L = L1 + L2; W = np.kron(W1, W2)
            t = np.moveaxis(phi.reshape([q] * n), list(range(a, a + L)), list(range(L))).reshape(q ** L, -1)
            c = W.conj().T @ t  # compressed coordinates
            rho = c @ c.conj().T
            cuts = (a > 0) + (a + L < n)
            r = min(W.shape[1], D ** cuts)
            sig = perturb(rho, s)
            eta = 1 - fid(rho, sig) ** 2
            etas.append(eta)
            new.append((a, L, W @ top(sig, r)))
        blocks = new
    a, L, W = blocks[0]
    assert W.shape[1] == 1
    infid = 1 - abs(np.vdot(W[:, 0], psi)) ** 2
    bound = 4 * sum(etas)
    assert infid <= bound + 1e-7, (infid, bound)
    return infid / bound if bound > 1e-6 else 0.0, len(etas)


worst2 = 0.0
for trial in range(60):
    n = int(rng.choice([4, 6, 8, 10])); D = int(rng.choice([2, 3]))
    ratio, nb = run(n, D, 10 ** rng.uniform(-4, -1.5))
    worst2 = max(worst2, ratio)
print(f"(1) max loss/eta = {worst1:.3f} (bound 4), max loss/trace = {worst1t:.3f} (bound 2)  (2) max final infidelity / (4 sum eta) = {worst2:.3f}")
print("all asserts passed")
