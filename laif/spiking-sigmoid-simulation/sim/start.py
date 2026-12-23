"""Start with silent neurons (Corollary in README.md): with the chain c_1..c_4 the simulation agrees with the sigmoid network, without it it need not.

G: input x (always on), 50 inhibitory u_j with bias 1, a chain x -> d1 -> d2, and z, which d2 switches on, u_j blocks and a self-loop keeps on.
Threshold neurons with lambda = 1. The noise of a neuron is 0 in the rounds 1..4, since the noise circuit starts silent."""
import numpy as np
from noise import digit_counts, params

L, U = 30.0, 50
n = U + 3                                                   # u_1..u_50, d1, d2, z
W, b, inp = np.zeros((n, n)), np.r_[np.ones(U), L, L, L], np.zeros(n)
W[U, U + 1] = W[U + 1, U + 2] = 2 * L; W[:U, U + 2] = -4 * L; W[U + 2, U + 2] = 300 * L; inp[U] = 2 * L
C = 1 + 2.0 ** (params(4)[2] + 2) + np.maximum(W, 0).sum(0).max() + 2 * L


def noise(rng, m, shape):
    g, K, M, D, c = params(m)
    E = sum(2.0 ** (k - K) * (rng.random((*shape, g)) < r / 2 ** c) for k, r in enumerate(digit_counts(m)))
    A = np.minimum(rng.geometric(.5, shape), g)
    return (2 * rng.integers(0, 2, shape) - 1) * np.where(np.arange(g) < A[..., None], E, 0).max(-1)


def run(rng, runs, T, m=None, chain=False):
    """States of z in the rounds 0..T; m = None is the sigmoid network."""
    s, c, out = np.zeros((runs, n)), np.zeros(4), []
    for t in range(1, T + 1):
        x = s @ W + inp - b
        if m is None:
            s = (rng.random((runs, n)) < 1 / (1 + np.exp(-np.clip(x, -700, 700)))).astype(float)
        else:
            Z = noise(rng, m, (runs, n)) if t > 4 else 0
            s = (x + Z + (C * (c[3] - 1) if chain else 0) > 0).astype(float)
            c = np.r_[1.0, c[:3]]
        out.append(np.r_[s[:, U + 2].mean(), s[:, :U].mean()])
    return np.array(out)


if __name__ == "__main__":
    rng, runs, T = np.random.default_rng(0), 2000, 12
    a, plain, chain = run(rng, runs, T), run(rng, runs, T + 4, 4), run(rng, runs, T + 4, 4, True)
    print("share of runs with z on in the last round: sigmoid %.4f, no chain %.4f, chain %.4f" % (a[-1, 0], plain[-1, 0], chain[-1, 0]))
    assert plain[-1, 0] == 1 and (chain[:4] == 0).all()
    print("largest difference of the mean activity of z and of u over the rounds:", np.abs(chain[4:] - a).max(0).round(4))
    assert np.abs(chain[4:, 0] - a[:, 0]).max() < .01 and np.abs(chain[4:, 1] - a[:, 1]).max() < 2 ** -4
