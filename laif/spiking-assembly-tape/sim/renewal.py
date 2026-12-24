"""The stacks L and U with the full dynamics: inner edges, two symbols in two parts, pushes with a stimulus that fires twice, and the
renewal of d(t) = 4*2^v(t) cells through U after every operation. Counts symbols that are read wrongly.
With ONCE every edge is strengthened at most once, which removes the growth of the weights in a set that fires often."""
import numpy as np
n, k, p, b = 10000, 250, .5, 3.; g = 1 + b*(2*np.log(n/k)*(1-p)/(p*k))**.5
ONCE = False
class Stack:
    def __init__(s, r): s.r, s.I, s.L, s.h, s.X, s.true = r, [{}, {}, {}], [{}, {}, {}], 0, None, []
    def total(s, W, A):
        v = np.zeros(n, np.float32)
        for i in A.tolist():
            if i not in W: W[i] = (s.r.random(n, np.float32) < p).astype(np.float32)
            v += W[i]
        return v
    def grow(s, W, a, c):
        for i in a.tolist(): w = W[i][c]*g; W[i][c] = np.minimum(w, g) if ONCE else w
    def top(s, x, part=None):
        x = x + s.r.random(n)*1e-3
        if part is not None: x[(np.arange(n) >= n//2) != part] = -1
        return np.argpartition(-x, k)[:k]
    def push(s, sym):
        s.h += 1; a = -s.h % 3; i = (a+1) % 3; st = s.r.binomial(k, p, n).astype(float); A = s.top(st, sym)
        st[A] *= g; A2 = s.top(st + s.total(s.I[a], A), sym)
        if s.h > 1:
            X1 = s.top(s.total(s.I[i], s.X)); s.grow(s.I[i], s.X, X1)
            X2 = s.top(s.total(s.I[i], X1) + s.total(s.L[a], A)); s.grow(s.I[i], X1, X2); s.grow(s.L[a], A, X2)
        s.grow(s.I[a], A, A2); A3 = s.top(s.total(s.I[a], A2)); s.grow(s.I[a], A2, A3); s.X = A3; s.true.append(sym)
    def read(s): return int((s.X >= n//2).mean() > .5)
    def pop(s):
        a = -s.h % 3; s.h -= 1; s.true.pop()
        if s.h: Y = s.top(s.total(s.L[a], s.X)); s.grow(s.L[a], s.X, Y); s.X = Y
def run(T, seed):
    r = np.random.default_rng(seed); L, U = Stack(r), Stack(r); bad = reads = pushes = 0
    for x in r.integers(0, 2, 5*T): L.push(int(x)); pushes += 1
    def take(S):
        nonlocal bad, reads
        x = S.read(); bad += x != S.true[-1]; reads += 1; S.pop(); return x
    for t in range(1, T+1):
        if r.random() < .5: L.push(int(r.integers(2))); pushes += 1
        else: take(L)
        d = 4*(t & -t)
        for _ in range(d): U.push(take(L)); pushes += 1
        for _ in range(d): L.push(take(U)); pushes += 1
    while L.h: take(L)
    return dict(T=T, pushes=pushes, reads=reads, wrong=int(bad))
if __name__ == '__main__':
    print(f'n={n} k={k} 1+beta={g:.2f} n/(2k)={n//(2*k)}', flush=True)
    for ONCE in (False, True):
        for T in (2, 4):
            for seed in (1, 2): print('once' if ONCE else 'model', run(T, seed), flush=True)
