"""Simulation of the spiking network of [1] with one hidden layer: Bernoulli inputs, hidden layer trained with exponential weights and
selected by a threshold, then three rules for the output weights. Usage: network.py [seed]"""
import numpy as np, itertools, sys
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
def soft(G): z = np.exp(G-G.max(-1, keepdims=True)); return z/z.sum(-1, keepdims=True)
def run(name, inp, nI, cls, s1, M=400, Th=2000, N=10000, T=200, theta=.02):
    n = sum(map(len, cls)); K = len(cls); lab = np.zeros(n, int)
    for k, q in enumerate(cls): lab[q] = k
    order = lambda R: np.concatenate([rng.permutation(n) for _ in range(R//n)])
    P = np.array(list(itertools.combinations(range(nI), 2))); G = np.zeros((len(P), nI))
    for o in order(M):                                     # hidden layer: gain (6), EWA
        X = inp(o, Th).astype(float); G += (X[:, P[:, 0]]*X[:, P[:, 1]]).T @ X/Th
    w = soft(np.sqrt(8*np.log(nI)/M)*G)
    def hid(o, T, w):
        X = inp(o, T).astype(float); X = np.vstack([np.zeros(nI), X[:-1]])      # X_{t-1}, X_0 = 0
        return rng.random((T, len(w))) < np.clip(-.5+X @ w.T, 0, None)
    keep = np.any([hid(o, Th, w).mean(0) >= s1 for o in range(n)], 0); P = P[keep]; w = w[keep]; J = len(P)
    seq = order(N); x = np.array([hid(o, T, w).mean(0) for o in seq]); Nk = np.bincount(lab[seq], minlength=K)
    eta = np.sqrt(2*np.log(J)/N)/n; res = {}
    for rule, a in (('original', 1), ('loss-only', 0)):    # gain (7); loss-only drops its positive part
        res[rule] = np.array([soft(eta*(a*(x*(lab[seq] == k)[:, None]).sum(0)*N/Nk[k] - sum((x*(lab[seq] == l)[:, None]).sum(0)*N/Nk[l]/(K-1) for l in range(K) if l != k))) for k in range(K)])
    G = np.zeros((K, J)); u = np.zeros(K); W = np.full((K, J), 1/J); U = 0; clean = None; bad = False
    for m, o in enumerate(seq):                            # error-driven rule, parameter-free rate, stop at first clean block
        k = lab[o]; p = W @ x[m]; r = max((i for i in range(K) if i != k), key=lambda i: p[i])
        if p[k]-p[r] <= theta:
            bad = True; U += 1
            for i, s in ((k, 1), (r, -1)): G[i] += s*x[m]; u[i] += 1; W[i] = soft(np.sqrt(8*np.log(J)/(u[i]+1))*G[i])
        if m % n == n-1:
            if not bad: clean = m+1; break
            bad = False
    res['error-driven'] = W; print(name, '| J1 kept', [''.join(chr(97+i) for i in p) for p in P], '| updates', U, 'stopped after', clean)
    for rule, W in res.items():
        acc = np.zeros(n); rate = np.zeros((n, K))
        for o in range(n):
            for _ in range(200):
                h = np.vstack([np.zeros(J), hid(o, 200, w)[:-1]]); c = (rng.random((200, K)) < h @ W.T).sum(0); rate[o] += c/200/200
                acc[o] += np.all(c[lab[o]] > np.delete(c, lab[o]))/200
        print('  %-13s accuracy per object' % rule, np.round(acc, 2), 'own rate - best rival', np.round([rate[o, lab[o]]-np.delete(rate[o], lab[o]).max() for o in range(n)], 3))
    return res
def indep(objs, p, eps=0):
    fs = sorted(set(''.join(objs))); R = np.array([[p if f in o else eps for f in fs] for o in objs]); return (lambda o, T: rng.random((T, len(fs))) < R[o]), len(fs)
def exclusive(objs, p):                                    # at each t one of two slots; the feature pair in the slot fires
    fs = sorted(set(''.join(sum(objs, [])))); R = np.array([[[p if s < len(o) and f in o[s] else 0 for f in fs] for s in (0, 1)] for o in objs])
    return (lambda o, T: rng.random((T, len(fs))) < R[o][rng.integers(0, 2, T)]), len(fs)
if __name__ == '__main__':
    i, m = indep(['abf', 'cef', 'ef', 'df'], .8); run('E1', i, m, [[0, 1, 2], [3]], .16)
    i, m = indep(['abc', 'abd', 'abe', 'fg', 'fgh'], .8); run('E4', i, m, [[0, 1], [2, 3, 4]], .16)
    i, m = indep(['abc', 'abd', 'abe', 'fg', 'fgh'], .8, .05); run('E4, spontaneous rate 0.05', i, m, [[0, 1], [2, 3, 4]], .16)
    i, m = exclusive([['ab'], ['cd', 'gh'], ['ab', 'ef'], ['ij']], .9); run('Problem P of Theorem 8', i, m, [[0, 1], [2, 3]], .1, theta=.01)
