"""Full Davies generator for n = 2 and 3 sites, built from its definition: the spectrum on the span of the block projections is compared
with the rate formula in PROOF.md, 0.2, and the lowest eigenvalue in the two other symmetry sectors is printed. Floating point."""
import sys, itertools, math, numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
from chain import chain, bmin, diagrams
def gm(d):
    out = []
    for i in range(d):
        for j in range(i+1, d):
            a = np.zeros((d, d), complex); a[i, j] = a[j, i] = 1; out.append(a)
            a = np.zeros((d, d), complex); a[i, j] = -1j; a[j, i] = 1j; out.append(a)
    for l in range(1, d):
        out.append(np.diag([1.]*l+[-l]+[0.]*(d-l-1)).astype(complex)*math.sqrt(2/(l*(l+1))))
    return out
def perm(n, d, s):                                                      # permutation operator as index array
    idx = np.arange(d**n).reshape((d,)*n); return idx.transpose(s).ravel()
def full(n, d, beta):
    N = d**n; H = np.zeros((N, N)); I = np.arange(N)
    for i, j in itertools.combinations(range(n), 2):
        s = list(range(n)); s[i], s[j] = j, i; H[I, perm(n, d, s)] -= 1/n
    E, U = np.linalg.eigh(H); E = np.round(E*n)/n                       # energies are integers / n
    lev = np.unique(E); P = [np.nonzero(E == e)[0] for e in lev]
    order = np.concatenate(P); E, U = E[order], U[:, order]
    sl, k = [], 0
    for p in P: sl.append(slice(k, k+len(p))); k += len(p)
    rho = np.exp(-beta*(E-E.min())); rho /= rho.sum()
    J = [U.conj().T@np.kron(np.kron(np.eye(d**i), a), np.eye(d**(n-1-i)))@U/math.sqrt(2*d) for i in range(n) for a in gm(d)]
    m = len(lev); g = lambda w: min(1., math.exp(-beta*w))
    # A(w)=sum P_E A P_E', w=E-E'. anticommutator part: K=sum gamma(w) A(w)^* A(w)
    K = np.zeros((N, N), complex)
    for A in J:
        for a in range(m):
            for b in range(m):
                B = A[sl[a], sl[b]]; K[sl[b], sl[b]] += g(lev[a]-lev[b])*B.conj().T@B
    pairs = [(a, b, c, e, g(lev[a]-lev[b])) for a in range(m) for b in range(m) for c in range(m) for e in range(m) if abs((lev[a]-lev[b])-(lev[c]-lev[e])) < 1e-9]
    Js = np.array(J); q = rho**.25; S = np.outer(q, q)                  # Y = rho^1/4 X rho^1/4 makes L Hermitian
    Jad = Js.conj().transpose(0, 2, 1)
    def L(X):
        Y = -.5*(K@X+X@K)
        for a, b, c, e, w in pairs:
            Y[sl[b], sl[e]] += w*np.einsum('kij,kjl->il', Jad[:, sl[b], sl[a]]@X[sl[a], sl[c]], Js[:, sl[c], sl[e]], optimize=True)
        return Y
    Pm = [perm(n, d, s) for s in itertools.permutations(range(n))]
    Uh = U.conj().T
    def sym(X):                                                         # average over S_n
        Z = U@X@Uh; return Uh@(sum(Z[np.ix_(p, p)] for p in Pm)/len(Pm))@U
    return L, sym, S, U, E, rho, sl, J
def low(n, d, beta):
    L, sym, S, U, E, rho, sl, J = full(n, d, beta); N = d**n
    parts = [(s) for s in diagrams(n, d)]
    # central projections of blocks l: joint eigenspaces of quadratic and cubic class sums are enough for these n
    G = [sum(np.kron(np.kron(np.eye(d**i), np.outer(np.eye(d)[a], np.eye(d)[b])), np.eye(d**(n-1-i))) for i in range(n)) for a in range(d) for b in range(d)]
    G = np.array(G).reshape(d, d, N, N); C3 = np.einsum('abij,bcjk,cakl->il', G, G, G, optimize=True)
    H2 = np.einsum('abij,bajk->ik', G, G, optimize=True); M = U.conj().T@(H2+math.pi/7*(C3+C3.conj().T))@U
    ev, W = np.linalg.eigh((M+M.conj().T)/2); lab = np.concatenate([[0], np.cumsum(np.diff(ev) > 1e-6)]); nb = lab[-1]+1
    Pr = [W[:, lab == k]@W[:, lab == k].conj().T for k in range(nb)]
    assert nb == len(parts), (nb, len(parts))
    def toA(X): return sum(np.trace(p@X)/np.trace(p)*p for p in Pr)
    # chain on A_d straight from the definition
    R = np.array([[np.trace(Pr[i]@L(Pr[j])).real/np.trace(Pr[i]).real for j in range(nb)] for i in range(nb)])
    chain = np.sort(-np.linalg.eigvals(R).real)
    def sector(proj):
        rng = np.random.default_rng(3)
        f = lambda v: (lambda X: (S*(-L(proj(X/S))+50*(X/S-proj(X/S)))).ravel())(v.reshape(N, N))
        v0 = (S*proj(rng.normal(size=(N, N))+0j)).ravel()
        return eigsh(LinearOperator((N*N, N*N), matvec=f, dtype=complex), k=1, which='SA', v0=v0, tol=1e-7)[0][0]
    Kd = sector(lambda X: (lambda Z: Z-toA(Z))(sym(X)))
    ns = sector(lambda X: X-sym(X))
    return chain, Kd, ns
def formula(n, d, beta):
    S, lp, R, C, W = chain(n, d, beta); M = np.zeros((len(S),)*2); np.add.at(M, (R, C), W)
    return np.sort(np.linalg.eigvals(np.diag(M.sum(1))-M).real)
if __name__ == "__main__":
    for d, n in ((3, 2), (3, 3)):
        for beta in (0., bmin(d)[0], float(d), d+2.):
            ch, Kd, ns = low(n, d, beta); err = np.abs(ch-formula(n, d, beta)).max(); assert err < 1e-9 and n*Kd > 1-1e-6
            print(f"d={d} n={n} beta={beta:.4f} chain gap {ch[1]:.6f} (formula error {err:.0e})  K_d: n x bottom {n*Kd:.4f}  not permutation invariant: bottom {ns:.4f}", flush=True)
