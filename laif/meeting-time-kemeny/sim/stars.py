"""Tests of STARS.md on random stars: the three cases of Theorem 6 and formula (4).
Usage: python stars.py [number of stars per case] [seed]"""
import sys
import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)

def solve(pi, rate):
    """Meeting times and Kemeny's constant from the generator."""
    n = len(pi); Q = np.zeros((n, n))
    Q[1:, 0] = rate; Q[0, 1:] = pi[1:] * rate / pi[0]
    Q -= np.diag(Q.sum(1))
    A = np.kron(Q, np.eye(n)) + np.kron(np.eye(n), Q)
    off = [i * n + j for i in range(n) for j in range(n) if i != j]
    m = np.zeros(n * n); m[off] = np.linalg.solve(A[np.ix_(off, off)], -np.ones(len(off)))
    r = np.sqrt(pi); lam = np.linalg.eigvalsh(-(Q * r[:, None] / r[None, :]))[1:]
    return m.reshape(n, n), (1 / lam).sum()

big = {'a': 0.0, 'b': 0.0, 'c': 0.0}; err = 0.0; count = 0
for _ in range(N):
    n = int(rng.integers(1, 9)); w = np.exp(rng.uniform(0, 2) * rng.normal(size=n)); w /= w.sum()
    # case (a): pi_0 on or above the boundary 2 pi_0 + min pi_i = 1, where pi_i = (1 - pi_0) w_i
    low = (1 - w.min()) / (2 - w.min()); y = low if rng.random() < .5 and low > 0 else rng.uniform(max(low, .01), .99)
    m, K = solve(np.r_[y, (1 - y) * w], np.exp(rng.uniform(0, 2) * rng.normal(size=n)))
    big['a'] = max(big['a'], m.max() / K)
    # case (b)
    y = rng.uniform(.001, .99); pi = np.r_[y, (1 - y) * w]
    m, K = solve(pi, np.ones(n)); big['b'] = max(big['b'], m.max() / K)
    q = 1 + y; h = q / (q + 2 * pi[1:]); c = 2 * (1 + 2 * y) / (q * (h.sum() + 2 - n))
    f = c / 2 * (h[:, None] + h[None, :]); np.fill_diagonal(f, 0)
    err = max(err, abs(f - m[1:, 1:]).max(), abs(c * h - .5 - m[0, 1:]).max())
    # case (c): max tau <= K/4, which needs at least 5 leaves
    n = int(rng.integers(5, 13)); w = np.exp(rng.uniform(0, 2) * rng.normal(size=n)); y = rng.uniform(.001, .99)
    pi = np.r_[y, (1 - y) * w / w.sum()]; tau = np.exp(rng.uniform(0, 1) * rng.normal(size=n))
    if 4 * tau.max() <= ((1 - pi[1:]) * tau).sum():
        m, K = solve(pi, 1 / tau); big['c'] = max(big['c'], m.max() / K); count += 1
print(f"largest m/K: case (a) {big['a']:.9f}, case (b) {big['b']:.9f}, case (c) {big['c']:.9f} ({count} stars); error of (4): {err:.1e}")
assert max(big.values()) < 1 + 1e-8 and err < 1e-8 and count > 0
print("all tests passed")
