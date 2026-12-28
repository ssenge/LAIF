"""Exact dense check of PROOF.md: Lemma 1, Theorem 1 (gap, decay), Theorem 2 (upper bound). Asserts on every instance."""
import itertools, numpy as np, scipy.linalg as sl
rng = np.random.default_rng(1)
X = np.array([[0,1],[1,0]],complex); Y = np.array([[0,-1j],[1j,0]]); Z = np.diag([1.,-1]).astype(complex)
def op(N, d):
    M = np.eye(1)
    for i in range(N): M = np.kron(M, d.get(i, np.eye(2)))
    return M
def ham(N, E, Jx, Jy, Jz, hx, hz, hy=None):
    H = np.zeros((2**N,)*2, complex)
    for e,(i,j) in enumerate(E):
        for J,P in ((Jx,X),(Jy,Y),(Jz,Z)): H += J[e]*op(N,{i:P,j:P})
    for i in range(N):
        H += hx[i]*op(N,{i:X}) + hz[i]*op(N,{i:Z}) + (hy[i]*op(N,{i:Y}) if hy is not None else 0)
    return H
def data(H, N):
    """kappa, kappa', D, t, v, s read off the matrix by brute force (full space)."""
    n = 2**N; idx = np.arange(n); V = H.diagonal().real
    T = {S: H[idx, idx^S] for S in range(1,n) if np.abs(H[idx, idx^S]).max() > 1e-12}
    ind = lambda S,R: S & R == 0 and np.allclose(T[S][idx^R],T[S]) and np.allclose(T[R][idx^S],T[R])
    ki, kd, D = {}, {}, {S:0 for S in T}
    for S,R in itertools.permutations(T,2):
        c = ki if ind(S,R) else kd
        c[S^R] = c.get(S^R,0)+1
        if c is kd: D[S] += 1
    t = max(np.abs(a).max() for a in T.values())
    v = max(np.abs((V-V[idx^S])[np.abs(T[S])>1e-12]).max() for S in T)
    return max(ki.values(),default=0)/2, max(kd.values(),default=0), max(D.values()), t, v, max(bin(S).count("1") for S in T)
def study(name, H, N, gam, block, a_formula=None):
    """block: list of basis states of an invariant sector on which ker A is the constants."""
    kap, kapp, D, t, v, s = data(H, N)
    K1 = np.sqrt(2*kap); K2 = np.sqrt(8*kap*max(D-1,0))*t + 2*np.sqrt(kapp*D)*t + v
    if kap == 0: K1 = 0.
    b = np.array(block); m = len(b); h = H[np.ix_(b,b)]; I = np.eye(m)
    ad = np.kron(h, I) - np.kron(I, h.T)
    ham_d = np.array([[bin(p^q).count("1") for q in b] for p in b]).ravel()
    dd = 2*gam*ham_d; diag = np.arange(m)*(m+1); off = ham_d > 0
    adP = ad[:,diag]; A = (adP.conj().T@adP); assert np.abs(A.imag).max() < 1e-10; A = A.real
    w = np.linalg.eigvalsh(A); assert abs(w[0]) < 1e-9 and w[1] > 1e-9; a = w[1]
    if a_formula is not None: assert a >= a_formula - 1e-9, (a, a_formula)
    G2 = (ad@adP)[off]; G2 = (G2.conj().T@G2).real
    for th in np.logspace(-3,3,13):   # Lemma 1, implied family of matrix inequalities
        assert np.linalg.eigvalsh((1+th)*K1**2*A@A + (1+1/th)*K2**2*A - G2)[0] > -1e-7*(1+np.abs(G2).max())
    M = (K1+K2/np.sqrt(a))/np.sqrt(2*gam) + np.sqrt(2*gam*s/a)
    lower = 1/(M**2 + 1.5/gam + 2/np.sqrt(a)); nu = 1/(M**2+1/gam)/(2*(1+8**-.5))
    L = -1j*ad - np.diag(dd)
    ev = np.sort(-np.linalg.eigvals(L).real); gap = ev[1]
    assert abs(ev[0]) < 1e-7 and lower <= gap + 1e-9, (lower, gap)
    up = np.nan
    if np.abs(H.imag).max() < 1e-12:   # Theorem 2, trial functions = all eigenvectors of A
        U = np.linalg.eigh(A)[1][:,1:]
        for k in range(U.shape[1]):
            g = np.abs(adP@U[:,k])**2
            for lam in np.linspace(0, 2*gam, 400, endpoint=False)[1:]:
                if (g[off]/(dd[off]-lam)).sum() <= lam: up = np.nanmin([up, lam]); break
        if not np.isnan(up): assert gap <= up + 1e-9, (gap, up)
    pre = np.nan
    if m <= 16:   # decay with prefactor on the complement of the constants
        one = np.zeros(m*m); one[diag] = 1/np.sqrt(m); Q = np.eye(m*m) - np.outer(one,one)
        pre = max(np.linalg.norm(sl.expm(L*tt)@Q,2)*np.exp(nu*tt) for tt in np.array([.1,.5,1,3,10,30]))
        assert pre <= 1.4475
    print(f"{name:34s} g={gam:<4} kap={kap:.0f} kap'={kapp} D={D} K1={K1:.2f} K2={K2:6.2f} a={a:7.4f} | {lower:.5f} <= {gap:.5f} <= {up:.5f} | pre {pre:.3f}", flush=True)
path = lambda N: [(i,i+1) for i in range(N-1)]
cyc = lambda N: path(N)+[(0,N-1)]
full = lambda N: list(itertools.combinations(range(N),2))
sec = lambda N,k: [s for s in range(2**N) if bin(s).count("1")==k]
u = lambda n,lo=-1,hi=1: rng.uniform(lo,hi,n)
if __name__ == "__main__":
    for N in (2,3,4,5):
        E = path(N); e = len(E); z = np.zeros
        for g in (.3,1.,4.):
            study(f"Ising+X field h=1 N={N}", ham(N,E,z(e),z(e),np.ones(e),np.ones(N),z(N)), N, g, range(2**N), 4)
        study(f"Ising h=.3 N={N}", ham(N,E,z(e),z(e),np.ones(e),.3*np.ones(N),z(N)), N, 1., range(2**N), .36)
        study(f"Heisenberg+X field N={N}", ham(N,E,*(np.ones(e),)*3,np.ones(N),z(N)), N, 1., range(2**N), 4)
        hx = u(N,.5,1.5)
        study(f"random XYZ, fields xyz N={N}", ham(N,E,u(e),u(e),u(e),hx,u(N),u(N)), N, 1., range(2**N), 4*hx.min()**2)
        ev = [s for s in range(2**N) if bin(s).count("1")%2==0]
        if N > 2: study(f"XYZ (1,.4,.7) no field, even N={N}", ham(N,E,np.ones(e),.4*np.ones(e),.7*np.ones(e),z(N),z(N)), N, 1., ev, 4*.36)
    for nm,Ef in (("cycle",cyc),("complete",full)):
        E = Ef(4); e = len(E)
        study(f"random XYZ+field {nm} 4", ham(4,E,u(e),u(e),u(e),np.ones(4),u(4)), 4, 1., range(16), 4)
    def rw(N,E,J):
        W = np.zeros((N,N))
        for (i,j),x in zip(E,J): W[i,j]=W[j,i]=8*x*x
        return np.linalg.eigvalsh(np.diag(W.sum(1))-W)[1]
    for N in (3,4,5,6,7):
        E = path(N); e = len(E); one = np.ones(e)
        for k in range(1,N//2+1):
            study(f"XX path N={N} k={k}", ham(N,E,one,one,0*one,np.zeros(N),np.zeros(N)), N, 1., sec(N,k), rw(N,E,one))
        J = u(e,.5,1.5)
        study(f"XXZ random J,D,fields N={N} k={N//2}", ham(N,E,J,J,3*u(e),np.zeros(N),4*u(N)), N, 1., sec(N,N//2), rw(N,E,J))
    for nm,Ef in (("cycle",cyc),("complete",full)):
        E = Ef(5); e = len(E); J = u(e,.5,1.5)
        study(f"XXZ random {nm} 5 k=2", ham(5,E,J,J,u(e),np.zeros(5),u(5)), 5, 2., sec(5,2), rw(5,E,J))
    print("all assertions passed")
