"""Units on the edges between two consecutive areas of one group, with the timetable of the page: every link of a chain gets two units
when it is written and one when it is read; every step takes 1/S from every edge, not below 0. No neurons fire here.
Reports the largest number of units on an edge, and the largest noise of Bound 2 (units from a random k-set to one neuron, over pk)."""
import numpy as np
def run(M, n, k, periods, p=.5, seed=1):
    r = np.random.default_rng(seed); s = round(M*(n/k)**2); S = s+10; U = np.zeros((n, n), np.float32); last = np.zeros((n, n), np.int32)
    E = r.random((n, n)) < p; pick = lambda: r.choice(n, k, False); out = []
    def add(X, Y, t, x):
        q = np.ix_(X, Y); U[q] = np.maximum(U[q]-(t-last[q])/S, 0) + x; last[q] = t
    for w in range(periods):
        a = 3*S*w; links = [(i, pick(), pick()) for i in range(1, s+1, 5)]
        for i, X, Y in links: add(X, Y, a+i+2, 1); add(X, Y, a+i+3, 1)
        for i, X, Y in links: add(X, Y, a+S-4+i, 1)
        if w % 5 == 4:
            V = np.maximum(U-(a+S+s-3-last)/S, 0); out.append((V.max(), max((V[A]*E[A]).sum(0).max() for A in (pick() for _ in range(20)))/(p*k)))
    h = len(out)//2; f = lambda o, c: max(x[c] for x in o)
    print(f"M={M} n'={n} k={k} s={s}, {periods} sweeps of the group: most units {f(out[:h],0):.1f} / {f(out[h:],0):.1f}, noise/(pk) {f(out[:h],1):.2f} / {f(out[h:],1):.2f} (first / second half)", flush=True)
for a in ((.01, 1000, 10, 100), (.1, 1000, 10, 100), (.1, 3000, 100, 100), (.1, 6000, 200, 60), (.02, 6000, 200, 60), (.02, 12000, 400, 40)): run(*a)
