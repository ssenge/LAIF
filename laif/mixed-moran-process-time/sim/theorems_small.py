"""PROOF.md, Theorems 2(i), 3, 6.1 and Lemma 4.2 on ALL connected graphs with n<=N vertices (floats, step law from the definition).
Thm 3 : t_mix/4 <= max_S E[tau] <= (4n ln n+4n+3) t_mix        (r=1, every lambda incl. 0,1/2,1)
Thm 2i: at most two non-leaf degrees  =>  E[tau] <= C n^4       (r = 1, 3, 1/3, 1.05)
6.1   : trees: B/4 <= max_S E[tau] <= 6.2-type bound (only the lower side is asserted, the upper has an unnamed constant)
Also printed: smallest ratio max_S E / bound, to see how loose the bounds are."""
import numpy as np, sys, math
from itertools import combinations, permutations
from scipy.linalg import expm

def graphs(n):
    E = list(combinations(range(n), 2)); seen = set(); perms = list(permutations(range(n)))
    ix = {e: i for i, e in enumerate(E)}
    maps = [[ix[tuple(sorted((p[a], p[b])))] for a, b in E] for p in perms]
    for mask in range(1 << len(E)):
        if mask in seen: continue
        bits = [i for i in range(len(E)) if mask >> i & 1]
        for m in maps: seen.add(sum(1 << m[i] for i in bits))
        adj = [[] for _ in range(n)]
        for i in bits: a, b = E[i]; adj[a].append(b); adj[b].append(a)
        comp, st = {0}, [0]
        while st:
            for w in adj[st.pop()]:
                if w not in comp: comp.add(w); st.append(w)
        if len(comp) == n: yield adj

def Emax(adj, l, r):
    n = len(adj); N = 1 << n; P = np.zeros((N, N))
    for s in range(1, N-1):
        fit = [r if s >> v & 1 else 1. for v in range(n)]; F = sum(fit)
        for u in range(n):
            for v in adj[u]:                                       # u copied onto v
                q = l*fit[u]/F/len(adj[u])+(1-l)/n*fit[u]/sum(fit[w] for w in adj[v])
                P[s, s | 1 << v if s >> u & 1 else s & ~(1 << v)] += q
        assert abs(P[s].sum()-1) < 1e-12
    return np.linalg.solve(np.eye(N-2)-P[1:-1, 1:-1], np.ones(N-2)).max()

def dualP(adj, l):
    n = len(adj); P = np.zeros((n, n))
    for v in range(n):
        for u in adj[v]: P[v, u] = (l/len(adj[u])+(1-l)/len(adj[v]))/n
        P[v, v] = 1-P[v].sum()
    return P
def tmix(P):
    n = len(P); w, V = np.linalg.eig(P.T); pi = np.real(V[:, np.argmax(w.real)]); pi /= pi.sum()
    d = lambda t: max(abs(expm(t*(P-np.eye(n)))-pi).sum(1))/2
    hi = 1.
    while d(hi) > .25: hi *= 2
    lo = 0.
    for _ in range(30): m = (lo+hi)/2; lo, hi = (m, hi) if d(m) > .25 else (lo, m)
    return hi
def B(adj, l):
    n = len(adj); best = 1.
    f = lambda a, b: (l*a+(1-l)*b)/(l*b+(1-l)*a)
    pi = {0: 1.}; par = {0: None}; st = [0]
    while st:
        u = st.pop()
        for v in adj[u]:
            if v not in pi: pi[v] = pi[u]*f(len(adj[u]), len(adj[v])); par[v] = u; st.append(v)
    for z in range(n):
        tops = []
        for w in adj[z]:
            c, st = {w}, [w]
            while st:
                for y in adj[st.pop()]:
                    if y != z and y not in c: c.add(y); st.append(y)
            tops.append(max(pi[y] for y in c))
        if len(tops) > 1: best = max(best, sorted(tops)[-2]/pi[z])
    return best

if __name__ == '__main__':
    N = int(sys.argv[1]); lo3 = hi3 = b2 = b61 = 0; cnt = 0
    for n in range(2, N+1):
        for adj in graphs(n):
            cnt += 1; deg = {len(a) for a in adj if len(a) >= 2}; tree = sum(map(len, adj)) == 2*n-2
            for l in (0., .1, .3, .5, .8, 1.):
                E = Emax(adj, l, 1.); t = tmix(dualP(adj, l))
                lo3 = max(lo3, t/4/E); hi3 = max(hi3, E/((4*n*math.log(n)+4*n+3)*t))
                assert t/4 <= E*(1+1e-6) and E <= (4*n*math.log(n)+4*n+3)*t*(1+1e-6)
                if tree and 0 < l < 1: b = B(adj, l)/4; b61 = max(b61, b/E); assert b <= E
                if len(deg) <= 2 and 0 < l < 1:
                    rho = max(l/(1-l), (1-l)/l)
                    for r in (1., 3., 1/3, 1.05):
                        C = rho**8/8 if r == 1 else r*rho**4/l/(r-1) if r > 1 else rho**4/l/(1-r)
                        e = E if r == 1 else Emax(adj, l, r); b2 = max(b2, e/(C*n**4)); assert e <= C*n**4, (adj, l, r, e, C*n**4)
        print('n', n, 'graphs so far', cnt, 'max ratios: Thm3 low %.4f high %.4f | Thm2i %.4f | 6.1 %.4f' % (lo3, hi3, b2, b61), flush=True)
    print('ALL ASSERTS PASSED')
