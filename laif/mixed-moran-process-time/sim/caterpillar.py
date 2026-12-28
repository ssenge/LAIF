"""Mixed Moran process at r=1 on mirrored periodic caterpillars. Floats. Time unit: process steps.
Spine degrees: one half is k periods of (a,b,c), oriented so that pi increases OUTWARD; other half is the mirror image.
Every spine vertex gets the leaves that bring it to its degree. S0 = left half (spine + leaves).
Part 1: E[T] of the ACTUAL process (leaves lumped by count) vs the dual pair chain sandwich max_xy U <= E[T] <= sum_edges U.
Part 2: long spines, dual sandwich only; growth of log E[T] against log(pi(well)/pi(middle)).
Part 3: single-mutant start at the well and at the middle."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, math, sys
from mpmath import mp, mpf
mp.dps = 40

def logR(x, y, l): return math.log((l*x+(1-l)*y)/(l*y+(1-l)*x))
def spine(abc, k, l, outward=True):
    a, b, c = abc
    D = logR(a, b, l)+logR(b, c, l)+logR(c, a, l)          # drift of log pi along a,b,c,a,b,c,...
    right = [a, b, c]*k if (D > 0) == outward else [c, b, a]*k
    return right[::-1]+right, abs(D)
def rates(d, l):
    L = len(d); m = [d[i]-(1 if i in (0, L-1) else 2) for i in range(L)]
    assert min(m) >= 0
    ss = lambda i, j: l/d[j]+(1-l)/d[i]                    # spine i copies spine j   (x n)
    return L, m, L+sum(m), ss, [l+(1-l)/x for x in d], [l/x+(1-l) for x in d]  # spine<-given leaf, leaf<-spine

def actual(d, l):
    L, m, n, ss, sl, ls = rates(d, l)
    dims = [2*(x+1) for x in m]; N = math.prod(dims)
    st = np.array(np.unravel_index(np.arange(N), dims)); mul = [math.prod(dims[i+1:]) for i in range(L)]
    s = st % 2; k = st//2; rows, cols, vals = [], [], []
    idx = np.arange(N)
    def add(mask, delta, r):
        r = np.broadcast_to(r, N)[mask]; rows.append(idx[mask]); cols.append(idx[mask]+delta); vals.append(r)
    for i in range(L):
        for j in (i-1, i+1):
            if 0 <= j < L:
                add((s[i] == 0) & (s[j] == 1), mul[i], ss(i, j)/n); add((s[i] == 1) & (s[j] == 0), -mul[i], ss(i, j)/n)
        add((s[i] == 0) & (k[i] > 0), mul[i], k[i]*sl[i]/n); add((s[i] == 1) & (k[i] < m[i]), -mul[i], (m[i]-k[i])*sl[i]/n)
        add((s[i] == 1) & (k[i] < m[i]), 2*mul[i], (m[i]-k[i])*ls[i]/n); add((s[i] == 0) & (k[i] > 0), -2*mul[i], k[i]*ls[i]/n)
    P = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), (N, N))
    Q = (sp.diags(np.asarray(P.sum(1)).ravel())-P).tocsr()[1:-1, 1:-1].tocsc()   # states 0 and N-1 absorb
    x = sla.spsolve(Q, np.ones(N-2)); assert np.abs(Q@x-1).max() < 1e-6
    s0 = sum((1+2*m[i])*mul[i] for i in range(L//2))
    return x[s0-1], x.max(), n

def dual(d, l, starts):
    """classes: i = spine i, L+i = leaves at spine i. starts: list of vectors g over classes (probability weight of being a mutant)"""
    L, m, n, ss, sl, ls = rates(d, mpf(l))                  # 40-digit entries, float LU, refined with 40-digit residuals
    cls = [i for i in range(L)]+[L+i for i in range(L) if m[i]]
    pid = {}
    for a in range(len(cls)):
        for b in range(a, len(cls)):
            x, y = cls[a], cls[b]
            if x == y and (x < L or m[x-L] < 2): continue
            pid[x, y] = len(pid)
    R, C, V = [], [], []; diag = [mpf(0)]*len(pid)
    def move(p, x, y, r):                                  # lineage pair p -> {x,y}
        diag[p] += r
        q = pid.get((x, y), pid.get((y, x)))
        R.append(p); C.append(q); V.append(-r)
    for (x, y), p in pid.items():
        for u, w in ((x, y), (y, x)):                      # u moves, w stays
            if u >= L:
                i = u-L
                if w == i: diag[p] += ls[i]
                else: move(p, i, w, ls[i])
            else:
                for j in (u-1, u+1):
                    if 0 <= j < L:
                        if j == w: diag[p] += ss(u, j)
                        else: move(p, j, w, ss(u, j))
                if m[u]:
                    if w == L+u:
                        diag[p] += sl[u]
                        if m[u] > 1: move(p, w, w, (m[u]-1)*sl[u])
                    else: move(p, L+u, w, m[u]*sl[u])
    N = len(pid); lu = sla.splu(sp.csc_matrix(([float(v) for v in V+diag], (R+list(range(N)), C+list(range(N)))), (N, N))); out = []
    for g in starts:
        h = [n*(g[x]+g[y]-2*g[x]*g[y]) for x, y in pid]; U = [mpf(0)]*N
        for it in range(40):
            res = [mpf(a)-q*u for a, q, u in zip(h, diag, U)]
            for r, c, v in zip(R, C, V): res[r] -= v*U[c]
            dU = lu.solve(np.array([float(x) for x in res])); U = [u+float(x) for u, x in zip(U, dU)]
            if np.abs(dU).max() < 1e-12*float(max(U)): break
        else: raise ArithmeticError('refinement did not converge')
        U = np.array([float(u) for u in U]); assert U.min() > 0
        e = sum(U[pid[i, i+1]] for i in range(L-1))+sum(m[i]*U[pid[i, L+i]] for i in range(L) if m[i])
        out.append((U.max(), e))
    return out, n
def half(L): return [1. if (x % L) < L//2 else 0. for x in range(2*L)]
def single(L, i): return [1. if x == i else 0. for x in range(2*L)]
def barrier(d, l):                                          # log pi(max on the left half) - log pi(junction), spine only
    p = [0.]
    for x, y in zip(d, d[1:]): p.append(p[-1]+logR(x, y, l))
    mid = len(d)//2-1; return max(p[:mid+1])-p[mid], int(np.argmax(p[:mid+1]))

def part1():
    print('PART 1: actual process vs dual sandwich')
    for abc, k in (((2, 3, 4), 1), ((2, 3, 5), 1), ((2, 4, 6), 1)):
        for l in (.01, .1, .3, .49, .5, .51, .7, .9, .99):
            for o in (True, False):
                d, _ = spine(abc, k, l, o); L = len(d)
                if math.prod(2*(d[i]-(1 if i in (0, L-1) else 2)+1) for i in range(L)) > 40000: continue
                t, tmax, n = actual(d, l); (lo, hi), = dual(d, l, [half(L)])[0]
                assert lo*(1-1e-7) <= t <= hi*(1+1e-7), (d, l, lo, t, hi)
                print(d, 'n', n, 'lam', l, 'lo %.3f  E[T] %.3f  hi %.3f  max_S0 E[T] %.3f' % (lo, t, hi, tmax), flush=True)
def part2():
    print('PART 2+3: growth; columns k n log(barrier) log lo log hi | n^3 | single mutant at well lo..hi | at the middle lo..hi')
    for abc, ks in (((2, 20, 200), (2, 4, 6, 8, 10, 12, 14)), ((2, 4, 8), (2, 4, 8, 12, 16, 20))):
        for l in (.02, .1, .25, .45, .5, .55, .75, .9, .98):
            print(abc, 'lam', l, 'drift per period %.5f' % spine(abc, 1, l)[1])
            for k in ks:
                d, D = spine(abc, k, l); L = len(d); b, w = barrier(d, l)
                if b > 22: break                            # shortcut: float solves lose accuracy beyond this barrier
                (h, s, c), n = dual(d, l, [half(L), single(L, w), single(L, L//2-1)])
                print('  %3d %6d %8.3f %8.3f %8.3f | %6.2f | %7.3f %7.3f | %7.3f %7.3f' % (k, n, b, *map(math.log, h), 3*math.log(n), *map(math.log, s), *map(math.log, c)), flush=True)

if __name__ == '__main__':
    {'1': part1, '2': part2}[sys.argv[1]]()
    print('ALL ASSERTS PASSED')
