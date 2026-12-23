"""Shows m stimuli one after the other (own stimulus neurons, T steps each) and compares the sets that fire at the end.

  python sim/capacity.py       table of README.md (a few minutes on one core)

norm = "none": weights are kept as they are; "area": after each stimulus the weights inside the area that arrive at a neuron are scaled back to
their initial sum; "all": the same for all weights that arrive at a neuron, those from the stimuli included.
"""
import numpy as np


def final_sets(n, k, p, beta, T, m, norm, seed):
    r = np.random.default_rng(seed)
    G = (r.random((n, n), dtype=np.float32) < p).astype(np.float64)
    S = (r.random((m, k, n), dtype=np.float32) < p).astype(np.float64)
    W, area, total, sets = G.copy(), G.sum(0), G.sum(0) + S.sum((0, 1)), []
    for a in range(m):
        A, tie = None, r.random(n) * 1e-6
        for t in range(T):
            F = S[a].sum(0) + (0 if A is None else W[A].sum(0))
            B = np.lexsort((tie, -F))[:k]
            S[a][:, B] *= 1 + beta
            if A is not None:
                W[np.ix_(A, B)] *= 1 + beta
            A = B
        sets.append(set(A.tolist()))
        if norm == "area":
            W *= area / W.sum(0)
        if norm == "all":
            c = total / (W.sum(0) + S.sum((0, 1)))
            W *= c
            S *= c
    return sets


if __name__ == "__main__":
    m = 12
    for n, k, beta, T in ((2000, 220, 0.2, 60), (2000, 45, 0.45, 60), (2000, 220, 0.2, 6), (2000, 45, 0.45, 6)):
        for norm in ("none", "area", "all"):
            X = final_sets(n, k, 0.5, beta, T, m, norm, 1)
            first = [len(X[0] & x) / k for x in X[1:]]
            print(f"n={n} k={k} k^2/n={k * k / n:.1f} beta={beta} T={T} norm={norm:5} same as the first: {sum(x == X[0] for x in X[1:])} of {m - 1}, "
                  f"mean overlap with the first {np.mean(first):.2f}, neurons in some set {len(set().union(*X)) / k:.2f} k", flush=True)
