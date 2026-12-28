# mixture rule: (i,j) is good at lam iff a distribution w on proxies k != j has  sum_k w_k m_k(U) <= 0 for every cut U (i in U, j not in U), R = complement,
#   m_k(U) = min_{u in U} D(j,u) - lam*r_k(U),  r_k(U) = max_{y in R} max(D(k,y),D(i,y)) if k in U, D(i,k) if k in R.
# All 2^(m-2) cuts are enumerated (m <= 18). crit = least lam with a good candidate, floating point linear programs. usage: mixture.py file periods
import sys, numpy as np, highspy, json
def tables(D, i, j):                         # mu[U], r[k][U] over all cuts, U as bit mask over the m-2 other candidates
    m = len(D); ot = [x for x in range(m) if x not in (i, j)]; n = len(ot); N = 1 << n
    mu = np.empty(N); mu[0] = D[j, i]
    for b, x in enumerate(ot): mu[1 << b:2 << b] = np.minimum(mu[:1 << b], D[j, x])
    ks = [i]+ot; W = np.maximum(D[ks], D[i][None, :]); r = np.empty((len(ks), N)); full = N-1
    g = np.empty((len(ks), N)); g[:, 0] = W[:, j]                                       # g[k][R] = max of row k over R + {j}
    for b, x in enumerate(ot): g[:, 1 << b:2 << b] = np.maximum(g[:, :1 << b], W[:, x][:, None])
    r = g[:, full-np.arange(N)]
    for b, x in enumerate(ot):
        inR = (np.arange(N) >> b & 1) == 0; r[b+1, inR] = D[i, x]
    return mu, r, ks
def value(mu, r, lam, cols=None):            # max over weights on cuts of the smallest margin (= min over w of the largest mixture)
    K = r.shape[0]; h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 1)
    h.addVars(K+1, np.r_[np.zeros(K), -9.], np.r_[np.ones(K), 9.]); h.changeColCost(K, 1.)      # min t: sum w_k m_k(U) <= t, sum w = 1
    ix = np.arange(K+1, dtype=np.int32); h.addRow(1., 1., K, ix[:K], np.ones(K)); w = np.zeros(K); w[0] = 1; used = set()
    new = [0] if cols is None else list(cols)
    for _ in range(400):
        for c in new:
            if c in used: continue
            used.add(int(c)); h.addRow(-np.inf, 0., K+1, ix, np.r_[mu[c]-lam*r[:, c], -1.])
        h.run(); x = np.array(h.getSolution().col_value); w, t = x[:K], x[K]; v = mu-lam*(w@r); top = np.argpartition(-v, min(8, len(v)-1))[:8]; new = [int(c) for c in top if v[c] > t+1e-9 and int(c) not in used]
        if not new: break
    return t, w, used
def pair_crit(D, i, j, lo=1., hi=1.5, tol=1e-5):   # least lam at which (i,j) is good
    mu, r, ks = tables(D, i, j)
    def bad(l): return value(mu, r, l)[0] > 1e-9
    if not bad(lo): return lo
    while hi-lo > tol:
        x = (lo+hi)/2
        if bad(x): lo = x
        else: hi = x
    return hi
if __name__ == '__main__':
    from full_crit import load, pair
    D = np.array([[float(x) for x in r] for r in load(sys.argv[1])]); m = len(D); r = m//int(sys.argv[2]); res = []
    for j in range(r):
        c = sorted(((float(pair(D.tolist(), i, j, True) or 9), i) for i in range(m) if i != j), reverse=True); best = 0; arg = None
        for v, i in c:
            if v <= best: break
            y = pair_crit(D, i, j)
            if y > best: best, arg = y, i
        res.append(best); print('j', j, 'full rule %.4f' % c[0][0], 'mixture rule %.4f' % best, 'i', arg, flush=True)
    print(sys.argv[1].split('/')[-1], 'm', m, 'mixture rule %.4f' % min(res))
