"""The networks of this folder with the sigmoid of the model in place of exact gates: a neuron with threshold T and weighted sum s has the
potential 2s - 2T + 1 and fires with probability 1/(1 + e^(-potential/lam)), in every round and independently. The networks and the tests are
those of the other scripts in the folder. A gate error is a neuron that does not do what the exact gate does. Arguments: seed, seconds, values of 1/lam (12 16 20 if none are given)."""
import importlib.util, random, sys, time
import numpy as np

class Sigmoid:                                                       # stands for the vector of thresholds in "M @ x >= t"
    __array_ufunc__ = None; beta = 1; errors = left = 0
    def __init__(self, t, n): self.b = 2 * t - 1; self.count = np.arange(len(t)) >= n     # inputs are set from outside
    def __len__(self): return len(self.b)
    def __le__(self, s):
        Sigmoid.left -= 1
        if Sigmoid.left < 0: raise AssertionError('no result in time')
        pot = 2 * s - self.b; fire = np.random.logistic(size=len(pot)) > -Sigmoid.beta * pot.astype(float); Sigmoid.errors += int(((fire != (pot > 0)) & self.count).sum()); return fire

def noisy(module):
    old = module.Net.finish
    def finish(self, *a): old(self, *a); self.t = Sigmoid(self.t, self.n)
    module.Net.finish = finish

def equality():
    import equality as e; noisy(e); nets = []
    for n, b in ((36, 6), (100, 10)): M = -(-n // b); G, z, P = e.build(n, [[2 ** (i - j * b) if j * b <= i < j * b + b else 0 for i in range(n)] for j in range(M)], b, False); nets.append((n, G, z, M * P + 6))
    def case(n, G, z, T):
        def one(): X, Y = e.pairs(n); assert e.run(G, z, X + Y, T) == (X != Y)
        return 'n = %d, %d auxiliary neurons, %d rounds' % (n, G.size, T), one, T + 1
    n, b, M = 64, 8, 128; R = [[random.randrange(2 ** b) for _ in range(n)] for _ in range(M)]; H, u, P = e.build(n, R, b + 6, True); H.t.count[H.coins] = False
    def drawn():                                                     # one cycle with one random function, which may not see a difference
        X, Y = e.pairs(n); out = e.run(H, u, X + Y, P + 6); assert not (out and X == Y); return 'sketch' if X != Y and not out else None
    return [case(*c) for c in nets] + [('random functions, n = %d, %d auxiliary neurons, %d rounds' % (n, H.size, P + 6), drawn, P + 7)]

def winner():
    import winner as w, k_winners as kw; noisy(w)
    def single(A, nu, mu, K):
        G, y, S = w.build(A, nu, mu, K); n = G.n
        def one():
            r = np.array(w.rates(n, K - 1)); x = np.zeros(len(G.t), dtype=np.int64); alg = w.Algorithm(A, nu, mu, K); after = 0
            while after < 60:
                x[:n] = np.random.random(n) < r
                if x[S] and alg.won is None: alg.sample([int(v) for v in x[:n]])
                x = (G.M @ x >= G.t).astype(np.int64); after += alg.won is not None
                if after > 20: assert [i for i in range(n) if x[y[i]]] == [alg.won]
        return 'Theorem 1, A = %d, n = %d, %d auxiliary neurons' % (A, n, G.size), one, 10 ** 5
    def several(nu, mu, K, k):
        def one(): r = np.random.permutation(np.r_[np.random.uniform(2. ** -K, 1, k), np.random.uniform(0, 1, 2 ** nu - k) ** 3]); kw.run(nu, mu, K, k, r)
        return 'Theorem 4, n = %d, k = %d' % (2 ** nu, k), one, 10 ** 5
    def fair():
        G, y, coins = w.build_fair(3); G.t.count[coins] = False; r = np.array([.8, .4, .2, .2, .1, .1, .1, .1])
        def one():
            x = np.zeros(len(G.t), dtype=np.int64); seen = 0
            while seen < 30:
                x[:8] = np.random.random(8) < r; x[coins] = np.random.randint(0, 2, 3); x = (G.M @ x >= G.t).astype(np.int64); on = list(np.nonzero(x[y])[0]); seen += bool(seen or on)
                if seen == 10: first = on
                if seen >= 10: assert len(on) == 1 and on == first
        return 'Theorem 2, n = 8, %d auxiliary neurons' % G.size, one, 10 ** 5
    import stable
    def anywhere():
        net = stable.build(3, 5, 2, 12, False)
        def one(): top = 2. ** -random.uniform(0, 2); stable.run(net, 3, 5, 2, 12, False, top * np.random.permutation([1, .6, .24, .1, .1, .02, .02, 0]), 20000)
        return 'Theorem 6, n = 8, 20,000 rounds from a random state', one, 20001
    return [anywhere(), single(1, 3, 3, 3), single(4, 3, 4, 2), several(3, 3, 3, 5), several(4, 3, 4, 3), fair()]

def recovery(beta, rounds, readers=True):
    """the network of Theorem 6 (n = 8, n more neurons) goes on after gate errors: rounds without exactly one output of rate above r*/64"""
    import stable; G, y, ring, R = stable.build(3, 5, 2, 12, readers); Sigmoid.beta = beta; Sigmoid.errors = 0; Sigmoid.left = rounds; r = np.array([1, .6, .24, .1, .01, .01, .01, 0]) / 2; x = np.random.randint(0, 2, len(G.t)); bad = phases = 0; was = False
    for t in range(rounds):
        x[:8] = np.random.random(8) < r; x = (G.M @ x >= G.t).astype(np.int64); on = np.nonzero(x[y])[0]; now = t > 20000 and not (len(on) == 1 and r[on[0]] > r.max() / 64); bad += now; phases += now and not was; was = now
    print('recovery, 1/lam = %d: %d rounds, %d gate errors, %d rounds in %d phases without exactly one right output' % (beta, rounds, Sigmoid.errors, bad, phases), flush=True)

def clustering():                                                    # a run fails if a pattern is wrong although all sketches are right
    import cluster, sizes, adaptive; noisy(cluster)
    def wrap(name, f):
        def one():
            bad, slip = f()
            if slip: return 'sketch'
            assert bad == 0
        return name, one, 10 ** 6
    return [wrap('Theorem 1, n = 700, 30 patterns', lambda: cluster.run(700, 128, 1 / 2, 3, 64, 4, 3, 30)[5:7]), wrap('Theorem 5, n = 400, 20 patterns', lambda: sizes.run(400, 1 / 2, 3, 48, 4, 3, 20)[3][1:3]),
            wrap('Theorem 10, n = 60, 10 patterns', lambda: adaptive.run(60, 1 / 2, 2, 30, 3, 5, 3, 3, 10, float('inf'))[3][1:3])]

if __name__ == '__main__':
    seed, total = int(sys.argv[1]), float(sys.argv[2]); random.seed(seed); np.random.seed(seed); betas = [int(b) for b in sys.argv[3:]] or (12, 16, 20)
    cases = next(f for name, f in (('equality', equality), ('winner', winner), ('cluster', clustering)) if importlib.util.find_spec(name))()
    for name, one, limit in cases:
        for Sigmoid.beta in betas:
            stop = time.time() + total / len(cases) / len(betas); runs = right = clean = sketch = 0; Sigmoid.errors = 0
            while time.time() < stop or not runs:
                before = Sigmoid.errors; Sigmoid.left = limit; runs += 1
                try: s = one() == 'sketch'; sketch += s; ok = not s
                except AssertionError: ok = s = False
                right += ok; clean += Sigmoid.errors == before
                assert ok or s or Sigmoid.errors > before             # without a gate error every run is right
            print('%s: 1/lam = %d: %d runs, %d right, %d with an error of the random choices, %d without any gate error, %d gate errors in all' % (name, Sigmoid.beta, runs, right, sketch, clean, Sigmoid.errors), flush=True)
    if importlib.util.find_spec('stable'):
        for beta in (8, 10, 12, 16): recovery(beta, 400000)
