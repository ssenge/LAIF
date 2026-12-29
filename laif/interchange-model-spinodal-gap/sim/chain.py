"""Young-diagram chain of the mean-field SU(d) interchange model (Metropolis weights): exact sparse matrix, gap by an eigenvalue solver.
usage: chain.py [d n1 n2 ...]; default 3 100 200 400 800. Prints n^(1/3)*gap at beta_min(d)+tau*n^(-2/3) and at beta=d+tau*n^(-1/3), tau=-2,0,2.
Floating point, not part of the proof. At these n the values are still far from the limits (see README)."""
import sys, itertools, math, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
from scipy.optimize import minimize_scalar, brentq
def diagrams(n, d, m=None):
    m = n if m is None else m
    if d == 1:
        if n <= m: yield (n,)
        return
    for a in range(min(n, m), -(-n//d)-1, -1):
        for r in diagrams(n-a, d-1, a): yield (a,)+r
def chain(n, d, beta):
    S = np.array(list(diagrams(n, d))); N = len(S)
    l = S + np.arange(d-1, -1, -1)
    key = lambda A: A @ (n+1)**np.arange(d)
    k = key(S); o = np.argsort(k); ks = k[o]
    lf = np.array([math.lgamma(t+1) for t in range(n+d+1)])
    V = sum(np.log(l[:,i]-l[:,j]) for i in range(d) for j in range(i+1, d))
    E = -((S**2).sum(1)/2 - (S*(np.arange(d)+.5)).sum(1))/n          # -sum of contents / n
    lp = 2*V - lf[l].sum(1) - beta*E; lp -= lp.max()                  # log pi up to a constant
    R, C, W = [], [], []
    for i in range(d):
        for j in range(d):
            if i == j: continue
            T = S.copy(); T[:,i] -= 1; T[:,j] += 1
            ok = (T[:,i] >= 0) & np.all(np.diff(T, axis=1) <= 0, axis=1)
            v = S.copy(); v[:,i] -= 1
            ok &= np.all(np.diff(v, axis=1) <= 0, axis=1) & (v[:,-1] >= 0)
            I = np.nonzero(ok)[0]; L = l[I].astype(float)
            p = L[:,i]/n; q = np.ones(len(I))/d
            for m in range(d):
                if m != i: p = p*(1-1/(L[:,i]-L[:,m]))
            Lv = L.copy(); Lv[:,i] -= 1
            for m in range(d):
                if m != j: q = q*(1+1/(Lv[:,j]-Lv[:,m]))
            J = o[np.searchsorted(ks, key(T[I]))]
            R.append(I); C.append(J); W.append(n*p*q*np.minimum(1, np.exp(-beta*(E[J]-E[I]))))
    R, C, W = map(np.concatenate, (R, C, W))
    return S, lp, R, C, W
def gap(n, d, beta, k=3):
    S, lp, R, C, W = chain(n, d, beta); N = len(S)
    M = sp.csr_matrix((W, (R, C)), (N, N)); Mt = M.T.tocsr(); Mt.sort_indices(); M.sort_indices()
    A = M.copy(); A.data = -np.sqrt(M.data*Mt.data)                    # symmetrised
    A = A + sp.diags(np.asarray(M.sum(1)).ravel())
    w = np.sort(sla.eigsh(A.tocsc(), k=k, sigma=-1e-4, which='LM', return_eigenvectors=False))
    return w
def bmin(d):
    r = minimize_scalar(lambda r: (r+d-1)/(r-1)*math.log(r), bounds=(1.01, 50*d), method='bounded', options=dict(xatol=1e-12))
    return r.fun, r.x
def e0(mu, L=9., N=9000):
    """lowest eigenvalue of -d^2+(t^2+mu)^2/4-t"""
    from scipy.linalg import eigh_tridiagonal
    t = np.linspace(-L, L, N); h = t[1]-t[0]
    return eigh_tridiagonal(2/h**2+(t**2+mu)**2/4-t, -np.ones(N-1)/h**2, select='i', select_range=(0,0))[0][0]
def consts(d):
    b, r = bmin(d); x = r/(r+d-1); y = 1/(r+d-1)
    s = b*d/(d-1)                                                      # exponent slope of x-(1-x)/(d-1)
    G2 = -(d-1)*math.exp(-b*(x-y))*(-2*s+x*s*s)
    al, a = -G2/(2*d), (1-x)/d
    kap = (1-x)*(x-y)/d                                                # drift shift per unit beta
    return dict(b=b, r=r, x=x, y=y, alpha=al, a=a, scale=a**(1/3)*al**(2/3), mu=-kap/(al**(1/3)*a**(2/3)))
if __name__ == "__main__":
    arg = sys.argv[1:] or ["3", "100", "200", "400", "800"]
    d = int(arg[0]); c = consts(d); print({k: round(float(v), 6) for k, v in c.items()}, "e(0) =", round(e0(0), 6))
    # self-check: detailed balance
    S, lp, R, C, W = chain(12, d, 1.7); Q = {(i,j): math.exp(lp[i])*w for i,j,w in zip(R,C,W)}
    assert max(abs(Q[i,j]-Q[j,i]) for i,j in Q) < 1e-12
    print("limits of n^(1/3)*gap in the beta_min window, tau=-2,0,2:", [round(c['scale']*e0(c['mu']*t), 5) for t in (-2,0,2)])
    for n in map(int, arg[1:]):
        g = [gap(n, d, c['b']+t*n**(-2/3))[1]*n**(1/3) for t in (-2,0,2)]
        h = [gap(n, d, d+t*n**(-1/3))[1]*n**(1/3) for t in (-2,0,2)]
        print(n, "beta_min:", np.round(g,5), " beta=d:", np.round(h,5), flush=True)
