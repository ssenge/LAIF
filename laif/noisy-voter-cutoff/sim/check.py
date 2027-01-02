"""Exact checks (small graphs) of the inequalities in proofs/PROOFS.md. Asserts only; fixed seed."""
import itertools, math
import numpy as np
from scipy.linalg import expm
rng = np.random.default_rng(482)
def adj(n, E):
    N = [[] for _ in range(n)]
    for a, b in E: N[a].append(b); N[b].append(a)
    return N
GR = {"star5": adj(5, [(0,i) for i in range(1,5)]), "path5": adj(5, [(i,i+1) for i in range(4)]),
      "cyc5": adj(5, [(i,(i+1)%5) for i in range(5)]), "K4": adj(4, list(itertools.combinations(range(4),2))),
      "tree7": adj(7, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6)])}
def states(n, q): return np.array(list(itertools.product(range(q), repeat=n)))
def idx(S, q): return S @ (q ** np.arange(S.shape[1]-1, -1, -1))
def recol(S, q, v, a): T = S.copy(); T[:, v] = a; return idx(T, q)
def copyidx(S, q, u, w): T = S.copy(); T[:, u] = S[:, w]; return idx(T, q)
def C0(q, D, th): return 160*math.exp(1.5)*q*q*D*(1+D)/th**2
def S2(g, S, q):                       # sup over recolourings of sum_v |grad_v g|^2, at every state
    return sum(np.max([(g[recol(S,q,v,a)]-g)**2 for a in range(q)], axis=0) for v in range(S.shape[1]))

def semigroup():
    worst = 0
    for name, q, th in [("star5",2,.3),("path5",2,.3),("cyc5",2,.6),("K4",3,.4),("star5",3,.5),("tree7",2,.3)]:
        N = GR[name]; n = len(N); D = max(map(len, N)); S = states(n,q); m = len(S); L = -n*np.eye(m); r = np.arange(m)
        for v in range(n):
            for a in range(q): np.add.at(L, (r, recol(S,q,v,a)), th/q)
            for w in N[v]: np.add.at(L, (r, copyidx(S,q,v,w)), (1-th)/len(N[v]))
        h = .125; Ph = expm(h*L); P = [np.eye(m)]
        for _ in range(96): P.append(P[-1] @ Ph)
        mu = np.linalg.matrix_power(Ph, 400)[0]; C1 = C0(q,D,th)/th
        for k in (8, 16, 32, 48):
            s = k*h
            fs = [rng.integers(0,2,m).astype(float) for _ in range(20)]
            for x in rng.integers(0,m,10):          # alternate maximization of the gradient sum at x
                f = rng.integers(0,2,m).astype(float)
                for _ in range(15):
                    c = [max((P[k][recol(S,q,v,a)[x]]-P[k][x] for a in range(q)), key=lambda d: abs(d@f)) for v in range(n)]
                    f = (sum((d@f)*d for d in c) > 0).astype(float)
                fs.append(f)
            for f in fs:
                K = S2(P[k]@f, S, q).max(); worst = max(worst, K*math.exp(th*s)); assert K <= C0(q,D,th)*math.exp(-th*s)
                g = P[k]@f                          # local Poincare identity, Simpson rule, 0.05% margin
                ints = [P[32-j] @ sum((th/q)*sum((u[recol(S,q,v,a)]-u)**2 for a in range(q)) +
                        (1-th)/len(N[v])*sum((u[copyidx(S,q,v,w)]-u)**2 for w in N[v]) for v in range(n))
                        for j in range(33) for u in [P[j]@g]]
                I = h/3*(ints[0]+ints[-1]+4*sum(ints[1:-1:2])+2*sum(ints[2:-1:2])); V = P[32]@g**2-(P[32]@g)**2
                assert np.allclose(I, V, rtol=0, atol=.0005*V.max()+1e-12), (abs(I-V).max(), V.max())
        for x in rng.integers(0,m,10):              # Theorem 1 through its Chebyshev step with exact variances
            Dt = [abs(p[x]-mu).sum()/2 for p in P]
            for i, k in itertools.product(range(0,48,6), (8,16,32,48)):
                f = (P[i+k][x] > mu).astype(float); g = P[k]@f
                V = max(P[i][x]@g**2-(P[i][x]@g)**2, mu@g**2-(mu@g)**2)
                assert Dt[i] >= 1-8*V/Dt[i+k]**2-1e-9
                assert V <= C1*math.exp(-th*k*h)
        un = np.full(m,1/m)                          # uniform start: variance split + Efron-Stein, pair gap
        for i, k in ((8,8),(8,24),(24,16)):
            f = ((un@P[i+k]) > mu).astype(float); g = P[k]@f; nu = un@P[i]; G = P[i]@g
            Vn = un@G**2-(un@G)**2; loc = un@(P[i]@g**2-G**2)
            assert np.isclose(nu@g**2-(nu@g)**2, loc+Vn); assert Vn <= .5*un@S2(G,S,q)+1e-12
            for v in range(n):
                w = N[v][0]; eq = (S[:,v]==S[:,w])*1.; T = i*h
                assert mu@eq-nu@eq >= math.exp(-2*T)*(1-th)*(1-1/q)/(2*D)-1e-12
    print("semigroup checks ok; max of e^{theta s} * sum grad^2 found:", round(worst,3))

def skeleton():
    """Condition on rings. Exact law of X_s from x and x^v; orthogonality, chi^2 <= 2p/kappa, Bessel."""
    tight = 0; cnt = 0; both = 0
    for name, q, th in [("star5",2,.3),("path5",3,.4),("cyc5",2,1.),("K4",3,.2),("tree7",2,.5)]:
        N = GR[name]; n = len(N); D = max(map(len,N)); S = states(n,q); m = len(S); t2 = (th/2)/(1-th/2); hh = 1/(2*(1+D))
        B = states(n,2); s = 1.5
        for rep in range(40):
            # half the samples get crowded early rings, to reach option B (two short gaps)
            M = rng.poisson((1-th/2)*n*s); ts = np.sort(np.where(rng.random(M)<.5, rng.random(M)*s, rng.random(M)*hh))
            R = [(t, u, N[u][rng.integers(len(N[u]))]) for t, u in zip(ts, rng.integers(0,n,M))]
            x = rng.integers(0,q,n); xi = int(idx(x[None],q)[0])
            def flow(rows):
                t = 0.
                def line(rows, dt):
                    e = math.exp(-th/2*dt)
                    for v in range(n):
                        av = np.zeros_like(rows); tot = rows.reshape(rows.shape[0], q**v, q, -1).mean(2, keepdims=True)
                        av = np.broadcast_to(tot, (rows.shape[0], q**v, q, q**(n-v-1))).reshape(rows.shape)
                        rows = e*rows+(1-e)*av
                    return rows
                for tt, u, w in R:
                    rows = line(rows, tt-t); t = tt
                    c = np.zeros_like(rows); J = copyidx(S,q,u,w)
                    for k in range(rows.shape[0]): np.add.at(c[k], J, rows[k])
                    av = np.broadcast_to(rows.reshape(rows.shape[0],q**u,q,-1).mean(2,keepdims=True),
                                         (rows.shape[0],q**u,q,q**(n-u-1))).reshape(rows.shape)
                    rows = (1-t2)*c+t2*av
                return line(rows, s-t)
            fl = (x+1+rng.integers(0,q-1,n))%q
            init = np.zeros((n+1,m)); init[0,xi] = 1
            for v in range(n): y = x.copy(); y[v] = fl[v]; init[v+1, idx(y[None],q)[0]] = 1
            out = flow(init); P0 = out[0]; assert np.allclose(out.sum(1),1)
            H = []; chi = []
            for v in range(n):
                # p_v: propagate the set of sites connected to (v,0)
                law = np.zeros(2**n); law[1<<(n-1-v)] = 1; t = 0.
                def kill(law, dt):
                    e = math.exp(-th/2*dt)
                    for z in range(n):
                        bit = B[:,z]==1; new = law.copy(); new[bit] = e*law[bit]
                        np.add.at(new, recol(B,2,z,0)[bit], (1-e)*law[bit]); law = new
                    return law
                for tt,u,w in R:
                    law = kill(law, tt-t); t = tt; c = np.zeros_like(law)
                    np.add.at(c, copyidx(B,2,u,w), (1-t2)*law); np.add.at(c, recol(B,2,u,0), t2*law); law = c
                p = 1-kill(law, s-t)[0]
                ev = [(t_,u==v) for t_,u,w in R if u==v or w==v]
                d = out[v+1]-P0
                if ev and ev[0][1]: assert abs(d).sum() < 1e-10 and p < 1e-12; continue
                l1 = min(ev[0][0],hh) if ev else hh; kA = (1-math.exp(-th*l1/2))/q; k = kA
                if ev and ev[0][0] <= hh:
                    l2 = min(ev[1][0]-ev[0][0], hh) if len(ev)>1 else hh
                    kB = t2/q*(1-math.exp(-th*l2/2))/q; both += kB > kA; k = max(k,kB)
                    assert (P0 >= kB*out[v+1]-1e-13).all()
                assert (P0 >= kA*out[v+1]-1e-13).all()
                ok = P0 > 1e-15; c2 = (d[ok]**2/P0[ok]).sum(); assert c2 <= 2*p/k+1e-9; cnt += 1; tight = max(tight, c2*k/2/p if p > 1e-9 else 0)
                if c2 > 1e-9: H.append(d[ok]/P0[ok]); chi.append(c2)
            if H:
                H = np.array(H); W = P0[P0>1e-15]; Gm = (H*W)@H.T; assert np.allclose(Gm, np.diag(chi), atol=1e-7*max(chi)+1e-9)
                for _ in range(5):
                    f = rng.integers(0,2,len(W)); assert (((H*W)@f)**2/chi).sum() <= W@f**2+1e-7
    assert both > 0
    print(f"skeleton checks ok: {cnt} (rings, v) pairs, option B better in {both}; max chi2*kappa/(2p) = {tight:.3f}")

def lower():
    """Section 4: size of psi and the Schur bound, with starts balanced at every scale."""
    def tree(d, h):
        E=[]; lev=[0]; nx=1
        for i in range(h):
            new=[]
            for a in lev:
                for _ in range(d if i==0 else d-1): E.append((a,nx)); new.append(nx); nx+=1
            lev=new
        return adj(nx,E)
    def cubic(n):
        while True:
            z=rng.permutation(np.repeat(np.arange(n),3)).reshape(-1,2); z=[tuple(sorted(map(int,e))) for e in z]
            if all(a!=b for a,b in z) and len(set(z))==len(z): return adj(n,z)
    for N in (tree(3,7), cubic(400), adj(300,[(i,(i+1)%300) for i in range(300)])):
        n=len(N); P=np.zeros((n,n))
        for u in range(n): P[u,N[u]]=1/len(N[u])
        Dl=max(map(len,N)); dist=[0]+[None]*(n-1); Q=[0]
        for a in Q:
            for b in N[a]:
                if dist[b] is None: dist[b]=dist[a]+1; Q.append(b)
        w=np.linalg.eig(P); vec=np.real(w[1][:,np.argmin(np.real(w[0]))])
        for q in (2,3):
            for th in (.1,.7):
                for T in (.5,1.,2.):
                    U=expm(-(1-th)*T*(np.eye(n)-P)); assert U.sum(0).max()<=Dl+1e-9
                    for x in (np.array(dist)%q, (vec>0).astype(int), rng.integers(0,q,n)):
                        psi=math.exp(-th*T)*U@((x==0)-1/q)
                        assert Dl*(psi**2).sum()>=math.exp(-2*(2-th)*T)*n/q**2
                        assert ((psi@U)**2).sum()<=Dl*(psi**2).sum()+1e-9
    print("lower-bound checks ok")
semigroup(); skeleton(); lower()
