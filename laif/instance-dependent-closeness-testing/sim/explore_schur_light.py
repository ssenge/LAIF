"""Exploration: does the Schur shape separate heavy noise from the light part?
Spectrum p = K heavy letters of mass (1-mu)/K, D light letters of mass mu/D (null) or mu/D (1 +- eta) (alt).
lambda ~ RSK shape of an iid word (= Schur-Weyl measure). Statistics:
  plain  = content sum of lambda (= sum of all swaps)
  tail   = content sum of the rows beyond K, re-indexed as their own diagram
  oracle = content sum of RSK(light subword)   (what conditioning on H-perp would give)
Prints SNR = (mean_alt - mean_null) / std_null.
"""
import bisect, sys
import numpy as np

def rsk_shape(w):
    rows = []
    for x in w:
        for r in rows:
            i = bisect.bisect_right(r, x)
            if i == len(r):
                r.append(x); x = None; break
            r[i], x = x, r[i]
        if x is not None:
            rows.append([x])
    return [len(r) for r in rows]

def content(lam):
    return sum(l * (l - 1) / 2 - i * l for i, l in enumerate(lam))

def stats(rng, K, D, mu, eta, m):
    p = np.r_[np.full(K, (1 - mu) / K), np.full(D, mu / D) * np.r_[np.full(D // 2, 1 + eta), np.full(D - D // 2, 1 - eta)]]
    w = rng.choice(K + D, size=m, p=p / p.sum())
    lam = rsk_shape(w.tolist())
    light = w[w >= K]
    return content(lam), content(lam[K:]), content(rsk_shape(light.tolist()))

if __name__ == "__main__":
    K, D, mu, eta, m, T = [float(a) for a in sys.argv[1:7]]
    K, D, m, T = int(K), int(D), int(m), int(T)
    rng = np.random.default_rng(1)
    null = np.array([stats(rng, K, D, mu, 0.0, m) for _ in range(T)])
    alt = np.array([stats(rng, K, D, mu, eta, m) for _ in range(T)])
    for j, name in enumerate(["plain", "tail", "oracle"]):
        print(f"{name:7s} SNR = {(alt[:, j].mean() - null[:, j].mean()) / null[:, j].std():6.2f}   std_null = {null[:, j].std():.1f}")
