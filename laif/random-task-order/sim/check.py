"""Checks for proofs/PROOFS.md: real projections vs the order-free reduced system, the lemma inequalities, the constants."""
import numpy as np, math
from scipy.linalg import expm
rng = np.random.default_rng(0)

def params(T, N, Lam, eta, rho):
    nu = 2*np.pi/T; l2 = 2-2*np.cos(nu); lam = Lam*N; h = eta*lam
    y = np.arange(-(N-1), N); v = np.sqrt((1-abs(y)/N)/N)
    beta = lam/l2; bs = rho*N/l2; bb = 2*np.pi*N/np.sin(nu); n = len(y)+1      # index 0 = source line
    D0 = np.diag([2*beta]+[bb]*(n-1)).astype(float)
    H = np.diag(np.r_[0, 2*np.pi*y/np.sin(nu)]); H[0,1:] = H[1:,0] = h/np.sin(nu)*v
    V = np.r_[0, v]
    B, Bp = (D0+H)/2, (D0-H)/2
    assert min(np.linalg.eigvalsh(B)[0], np.linalg.eigvalsh(Bp)[0]) >= -1e-9*beta
    return dict(T=T, N=N, n=n, nu=nu, B=B, Bp=Bp, V=V, bs=bs, beta=beta, lam=lam, h=h, eta=eta)

def reduced(p, t=1.0):
    """limit of m*F (Lemma 1) and |P(1)|, from the system on Z_T x lines"""
    T, n = p['T'], p['n']; I = np.eye(T); S = np.roll(I, 1, axis=0)             # (Sc)(s)=c(s-1)
    s = p['bs']*np.outer(p['V'], p['V'])
    G = np.kron(I-S, p['B']+s) + np.kron(I-S.T, p['Bp']+s)
    mu = np.ones(T*n); mu[0] = T; r = 1/np.sqrt(mu)
    x0 = np.zeros(T*n); x0[0] = 1
    c = (r*(expm(-t*(r[:,None]*G*r))@x0)).reshape(T, n)
    ch = np.fft.fft(c, axis=0)/np.sqrt(T)
    R = p['B']+p['Bp']+2*s
    mF = 2/T*sum((ch[a].conj()@R@ch[a]).real for a in range(1, T))*t
    P = abs(ch[1]@p['V']); return mF, P, 4*p['bs']*P**2/T

def root(B):
    w, U = np.linalg.eigh(B); return (np.sqrt(np.clip(w, 0, None))*U).T

def full(p, m, pi):
    """genuine orthogonal projections, order pi reused m times, exact F"""
    T, n = p['T'], p['n']; s = np.outer(p['V'], np.ones(1))[:, 0]*np.sqrt(p['bs'])
    LB, LC = np.vstack([root(p['B']), s]), np.vstack([root(p['Bp']), s]); q = n+1
    r = np.ones((T, T, n)); r[np.arange(T), np.arange(T), 0] = 1/np.sqrt(T)
    dK = T*T*n; idx = np.arange(dK).reshape(T, T, n); Ps = []
    for j in range(T):
        X = np.zeros((2*T*q, dK))
        for l in range(T):
            X[l*q:(l+1)*q, idx[j,l]] += LB*r[j,l]
            X[(T+l)*q:(T+l+1)*q, idx[l,j]] += LC*r[l,j]
        Q, _ = np.linalg.qr(np.vstack([np.eye(dK), X/np.sqrt(m)])); Ps.append(Q@Q.T)
    w = np.zeros(dK+2*T*q); w[idx[np.arange(T), np.arange(T), 0]] = 1/np.sqrt(T)
    assert abs(w@w-1) < 1e-12 and max(np.abs(P@P-P).max() for P in Ps) < 1e-10
    M = np.eye(len(w))
    for j in pi: M = Ps[j]@M
    w = np.linalg.matrix_power(M, m)@w
    return sum(np.sum((w-P@w)**2) for P in Ps)/T

print("full projections: m*F for several orders, against the order-free limit")
for T, N, Lam, eta, rho in [(4, 1, 8, .3, 1.), (8, 2, 2, 1., 2.)]:
    p = params(T, N, Lam, eta, rho); lim = reduced(p)[0]
    for m in (10**4, 10**6):
        f = [m*full(p, m, rng.permutation(T)) for _ in range(4)]
        print(T, m, "m*F/limit", np.round(np.array(f)/lim, 6))
        assert np.ptp(f) < 1e-6*lim          # exactly the same F for every order
    assert max(abs(np.array(f)/lim-1)) < 1e-2

print("reduced system with the constants of the proof (N=floor(T/40))")
for T in (40, 80, 120):
    p = params(T, T//40, 64, .008, .01); mF, P, low = reduced(p)
    print(T, "P/eta %.4f  mF/T^2 %.3g  sink part/T^2 %.3g" % (P/p['eta'], mF/T**2, low/T**2))
    assert P >= .131*p['eta'] and mF >= low >= 1.3e-11*T**2

print("same family, larger parameters (N=T/20): growth like T^2")
for T in (40, 80, 120, 160):
    mF, P, low = reduced(params(T, T//20, 10, .15, .3)); print(T, "mF/T^2 %.3g sink %.3g" % (mF/T**2, low/T**2))
    assert low > 4e-7*T**2

# Section 5, first term: source line alone
for T in (40, 41, 90):
    nu = 2*np.pi/T; L = 2*np.eye(T)-np.roll(np.eye(T),1,0)-np.roll(np.eye(T),-1,0); r = np.ones(T); r[0] = T**-.5
    w, U = np.linalg.eigh(r[:,None]*L*r); l2 = 2-2*np.cos(nu); assert w[1] >= l2/4
    c1 = lambda t: (np.cos(nu*np.arange(T))*r)@(U*np.exp(-w*t))@U[0]/np.sqrt(T)
    assert min(c1(t) for t in np.geomspace(1e-3, 50*T*T, 400)) > -1e-12
    integ = sum(((np.cos(nu*np.arange(T))*r)@U[:,k])*U[0,k]/w[k] for k in range(1, T))/np.sqrt(T)
    assert abs(integ*l2 - T/(2*T-1)) < 1e-8
    sa = np.array([abs(math.sin(a*nu)/math.sin(nu)) for a in range(1, T)]); assert sa[sa > 1e-9].min() >= .5

# constants, worst case T=40
kap2 = 1/math.cos(math.pi/40)**2; ed = math.exp(-math.pi/20*40*math.tan(math.pi/40))
main = ed*(math.sin(math.pi/4)/(math.pi/4))**2*(.5-math.sqrt(2)*math.exp(-4))
rest = main - .01*math.sqrt(32) - math.sqrt(2)*kap2*512*.008**2
assert rest >= .131
print("remainder", rest, "c_limit", 4*.01/80/(4*math.pi**2)*(.131*.008)**2)
print("ALL OK")
