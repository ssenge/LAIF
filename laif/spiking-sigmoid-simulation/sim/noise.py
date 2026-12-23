"""Noise circuit for one sigmoid neuron (README.md): exact distribution of the noise, and the circuit layer by layer."""
from math import ceil, exp, log2
import numpy as np


def params(m):
    g, K, M = m + 2, m + 1, ceil(log2(2 * m + 4))
    D = K + M + 1
    return g, K, M, D, m + 2 + ceil(log2(g * D))


def digit_counts(m):
    g, K, M, D, c = params(m)
    return [int(2 ** c / (1 + exp(2.0 ** k))) for k in range(-K, M + 1)]


def worst_error(m):
    """Largest difference of the firing probabilities over all potentials x (lambda = 1), for both rules at ties."""
    g, K, M, D, c = params(m)
    q = np.array([1.0])                                     # law of 2^K * E~
    for i, r in enumerate(digit_counts(m)):
        p = r / 2 ** c
        new = np.zeros(2 ** (i + 1))
        new[:2 ** i], new[2 ** i:] = q * (1 - p), q * p
        q = new
    F = np.minimum(np.cumsum(q), 1)
    cdf = sum(2.0 ** -a * F ** a for a in range(1, g)) + 2.0 ** -(g - 1) * F ** g    # law of the maximum, A cut at g
    at = np.diff(np.r_[0, cdf])
    z = np.arange(len(q)) / 2 ** K
    sig = 1 / (1 + np.exp(-z))
    above = (1 - cdf) / 2                                   # P(Z~ > z) for z > 0, and at z = 0 without the atom
    worst = 0
    # P(fire | -x = z) lies between P(Z~ > z) and P(Z~ >= z); between two grid points it is constant and sigma is monotone
    nxt = np.r_[sig[1:], 1.0]
    for lo_sigma in (sig, nxt):
        worst = max(worst, np.abs(above - (1 - lo_sigma)).max())
    ge = above[1:] + at[1:] / 2
    return max(worst, np.abs(ge - (1 - sig[1:])).max(), at[0] / 2)


def circuit(rng, m):
    """One pass through the layers with threshold neurons; returns the noise and the value computed directly."""
    g, K, M, D, c = params(m)
    T = lambda x: int(x > 0)
    r, w = digit_counts(m), 2.0 ** np.arange(-K, M + 1)
    W = 2.0 ** (M + 2)
    co, f, s = rng.integers(0, 2, (g, D, c)), rng.integers(0, 2, g - 1), int(rng.integers(2))
    d = np.array([[T(co[i, k] @ 2.0 ** np.arange(c) - (2 ** c - r[k]) + .5) for k in range(D)] for i in range(g)])
    a = np.array([T(f[:i].sum() - i + .5) for i in range(g)])
    V = d @ w + W * a
    ge = {(i, j): T(V[i] - V[j] + 2.0 ** -(K + 1)) for i in range(g) for j in range(i + 1, g)}
    lt = {(i, j): T(V[j] - V[i] - 2.0 ** -(K + 1)) for i in range(g) for j in range(i + 1, g)}
    wins = [sum(ge[i, j] for j in range(i + 1, g)) + sum(lt[j, i] for j in range(i)) for i in range(g)]
    hp = np.array([[T(wins[i] + d[i, k] + s - (g + 1) + .5) for k in range(D)] for i in range(g)])
    hm = np.array([[T(wins[i] + d[i, k] - s - g + .5) for k in range(D)] for i in range(g)])
    A = next((i + 1 for i in range(g - 1) if f[i] == 0), g)
    return (hp @ w).sum() - (hm @ w).sum(), (2 * s - 1) * (d[:A] @ w).max()


if __name__ == "__main__":
    for m in range(1, 15):
        e = worst_error(m)
        assert e <= 2.0 ** -m, (m, e)
        print(f"m={m:2d}  worst error {e:.2e}  2^-m {2.0 ** -m:.2e}  (g, K, M, D, c) = {params(m)}")
    rng = np.random.default_rng(0)
    for m in (1, 2, 4, 7):
        for _ in range(1000):
            x, y = circuit(rng, m)
            assert x == y
    print("circuit equals the formula, 4000 passes")
