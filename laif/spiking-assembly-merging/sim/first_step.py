"""First step of the second stimulus for large n: share of the first set of a that fires for b.
Only the edges from the stimuli matter in this step, so no graph of the area is needed."""
import numpy as np
r = np.random.default_rng(1); c = 2**.5 - 1; p = .5
def overlap(n, k, mult, T, rho):
    lam = (2*np.log(n/k))**.5; s = (p*(1-p)*k)**.5; b = c*mult; beta = b*lam*s/(p*k); q = round(rho*k)
    Z = r.binomial(q, p, n); Xa = Z + r.binomial(k-q, p, n); Y = r.binomial(k-q, p, n); u = r.random(n)*.5
    top = lambda F: np.argpartition(-(F+u*1e-3), k)[:k]
    A = np.zeros(n, bool); A[top(Xa)] = True
    return A[top(Y + Z*np.where(A, (1+beta)**T, 1.))].mean()
for n, k in ((10**5, 10**4), (10**6, 10**4), (10**7, 10**4)):
    for mult, T in ((1.2, 3), (1.2, 8), (3, 3)):
        star = 1/(1+c*mult*T); lo, hi = 0., 1.
        for _ in range(9):
            m = (lo+hi)/2
            if overlap(n, k, mult, T, m) < .5: lo = m
            else: hi = m
        print(f'n={n} k={k} beta={mult}beta* T={T}: half overlap at rho={m:.3f}, rho*={star:.3f}, overlap at .5rho* {overlap(n,k,mult,T,.5*star):.3f}, at 1.5rho* {overlap(n,k,mult,T,min(1,1.5*star)):.3f}', flush=True)
