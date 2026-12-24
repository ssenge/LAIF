"""One stack in three areas with the full dynamics of a push: the stimulus fires twice, the old top set fires on by its inner edges,
inner edges and link edges are strengthened. N cells are pushed, then all are popped. No parts, no renewal.
The rows of the edge matrices are drawn when a neuron fires for the first time."""
import numpy as np
p, b = .5, 3.
def run(n, k, N, seed):
    r = np.random.default_rng(seed); g = 1 + b*(2*np.log(n/k)*(1-p)/(p*k))**.5
    I, L = [{}, {}, {}], [{}, {}, {}]                                        # inside area i; from area i to i+1
    def total(W, A):
        v = np.zeros(n, np.float32)
        for i in A.tolist():
            if i not in W: W[i] = (r.random(n, np.float32) < p).astype(np.float32)
            v += W[i]
        return v
    def grow(W, a, c):
        for i in a.tolist(): W[i][c] *= g
    top = lambda x: np.argpartition(-(x + r.random(n)*1e-3), k)[:k]
    cells = []; X = None
    for h in range(N):
        a, i = -h % 3, (1-h) % 3; s = r.binomial(k, p, n).astype(float)
        A = top(s); s2 = s.copy(); s2[A] *= g; A2 = top(s2 + total(I[a], A))
        if h:
            X1 = top(total(I[i], X)); grow(I[i], X, X1); X2 = top(total(I[i], X1) + total(L[a], A))
            grow(I[i], X1, X2); grow(L[a], A, X2)
        grow(I[a], A, A2); X = A2; cells.append(X)
    bad, low = 0, 1.
    for h in range(N-2, -1, -1):
        a = -(h+1) % 3; Y = top(total(L[a], X)); grow(L[a], X, Y); X = Y; o = np.isin(X, cells[h]).mean(); bad += o < .5; low = min(low, o)
    return int(bad), round(float(low), 2), round(float(g), 2)
if __name__ == '__main__':
    for n, k, N in ((6000, 60, 15), (6000, 60, 30), (20000, 200, 15), (20000, 200, 30), (20000, 400, 15), (20000, 400, 30), (20000, 400, 60)):
        print(f'n={n} k={k} b={b} cells={N}: (wrong pops, lowest overlap, factor 1+beta) in three runs', [run(n, k, N, s) for s in (1, 2, 3)], flush=True)
