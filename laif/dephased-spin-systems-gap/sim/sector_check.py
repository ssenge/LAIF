"""Corollary B, Theorems 2 and 3 on random graphs, couplings, fields and magnetisation sectors (floating point, about 40 s).
Independent of check.py: the Hamiltonian is built directly on the configurations of a sector, constants as printed in PROOF.md."""
import collections, itertools, time
import numpy as np
rng = np.random.default_rng(7); start = time.time(); stat = collections.defaultdict(list)
def ham(N, k, E, J, Jz, w):
    B = [sum(1 << i for i in c) for c in itertools.combinations(range(N), k)]; ix = {b: i for i, b in enumerate(B)}
    H = np.zeros((len(B),)*2)
    for b in B:
        s = [1-2*(b >> i & 1) for i in range(N)]
        H[ix[b], ix[b]] = np.dot(w, s) + sum(z*s[i]*s[j] for z, (i, j) in zip(Jz, E))
        for x, (i, j) in zip(J, E):
            if s[i] != s[j]: H[ix[b ^ 1 << i ^ 1 << j], ix[b]] += 2*x
    return B, H
def decay(b1, b2, N, g):
    """real parts and eigenvalues of -L on operators from sector b2 to sector b1"""
    (B1, H1), (B2, H2) = b1, b2
    d = 2*g*np.array([[bin(p ^ q).count("1") for q in B2] for p in B1]).ravel()
    ev = np.linalg.eigvals(1j*(np.kron(H1, np.eye(len(B2))) - np.kron(np.eye(len(B1)), H2.T)) + np.diag(d))
    return ev[np.argsort(ev.real)]
def laplace_gap(N, E, J):
    W = np.zeros((N, N))
    for x, (i, j) in zip(J, E): W[i, j] = W[j, i] = 8*x*x
    return np.linalg.eigvalsh(np.diag(W.sum(1)) - W)[1]
def first_real(ev, g): return ev[(abs(ev.imag) < 1e-6*(1+g)) & (ev.real > 1e-8)].real.min()
print("XX chain, gamma = 1, one particle: exact gap / formula (8) of [4]")
for N in range(5, 13):
    E = [(i, i+1) for i in range(N-1)]; J = np.ones(N-1); a = laplace_gap(N, E, J); f = 2-np.sqrt(4-a)
    b = ham(N, 1, E, J, 0*J, np.zeros(N)); g = decay(b, b, N, 1.)[1].real
    assert g <= f*(1+1e-9); print(f"  L={N:2d}  {g:.5f} / {f:.5f} = {g/f:.4f}")
while time.time()-start < 40:
    N = int(rng.integers(2, 7)); E = {(int(rng.integers(i)), i) for i in range(1, N)}; p = rng.choice([0, .3, 1])
    E = sorted(E | {e for e in itertools.combinations(range(N), 2) if rng.random() < p}); m = len(E)
    d = max(collections.Counter(sum(E, ())).values())
    J = rng.choice([-1, 1], m)*10**(rng.uniform(-1, .5, m)*rng.integers(2)); Jz = rng.normal(size=m)*rng.choice([0, 1, 5]); w = rng.normal(size=N)*rng.choice([0, 1, 5])
    a = laplace_gap(N, E, J); c = np.sqrt
    K1 = c(6); K2 = 2*abs(J).max()*(c(24*max(2*d-3, 0)) + 4*c(d*(d-1))) + 4*abs(w).max() + 4*d*abs(Jz).max()
    for k in range(1, N):
        b = ham(N, k, E, J, Jz, w); H = b[1]; V = H.diagonal(); O = H-np.diag(V)
        A = 2*(np.diag((O**2).sum(0)) - O**2); assert abs(np.linalg.eigvalsh(A)[1]/a-1) < 1e-7      # [6, (4.1)]
        eta = (O**2).sum()/((O**2).sum() + ((V-V.mean())**2).sum())
        for g in (10**rng.uniform(-1.3, 1.7), c(a/rng.uniform(4, 8))):      # the second value lies in the window 4g^2 <= a < 8g^2
            ev = decay(b, b, N, g); gap = ev[1].real; assert abs(ev[0]) < 1e-6
            M = (K1+K2/c(a))/c(2*g) + c(4*g/a); low = 1/(M*M + 1.5/g + 2/c(a)); assert low <= gap*(1+1e-7); stat["lower/gap"].append(low/gap)
            assert first_real(ev, g) <= 4*g*eta*(1+1e-6); stat["gap/(4 gamma eta)"].append(gap/(4*g*eta))          # Theorem 3
            if a < 4*g*g*(1-1e-6):
                up = 2*g-c(4*g*g-a); assert first_real(ev, g) <= up*(1+1e-6); stat["gap/upper, a<4g^2"].append(gap/up)   # Theorem 2
            elif a < 8*g*g: stat["gap/(a/2g), 4g^2<=a<8g^2 (can exceed 1)"].append(gap*2*g/a)
            if k+1 < N and len(H) <= 10: assert decay(b, ham(N, k+1, E, J, Jz, w), N, g)[0].real >= 2*g*(1-1e-9)   # off-diagonal blocks
print("all assertions passed")
for n, x in stat.items(): print(f"  {n:26s} n={len(x):5d} min={min(x):.4f} max={max(x):.4f}")
