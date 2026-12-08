"""Count-corrected tail statistic (Theorem 6) on a diagonal two-level instance with mu > sqrt(D) eps.
sigma: K eigenvalues (1-mu)/K, D eigenvalues mu/D; rho shifts the light eigenvalues by +-eps/D (alternating, traceless).
Y = content of the rows below K; Y~ = Y - C(R, 2)/D with R the number of boxes in those rows.
Z = Y(rho) + Y(sigma) - 2 Y(tau), tau = (rho + sigma)/2. Predicted mean under the alternative: C(M,2) eps^2/(2D).
Checks: corrected null mean within 3 se of 0, corrected null sd at most half the uncorrected one, corrected
alternative mean within 25% + 3 se of the prediction.
Run: python -I corrected_tail_demo.py   (one core, a few minutes)"""
import bisect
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


def content(rows):
    return sum(r * (r - 1) / 2 - j * r for j, r in enumerate(rows))


def ys(word, K, D):
    tail = rsk_shape(word)[K:]
    R = sum(tail)
    return np.array([content(tail), content(tail) - R * (R - 1) / 2 / D])


if __name__ == "__main__":
    rng = np.random.default_rng(20261208)
    K, D, mu, eps, M, T = 2, 50, 0.45, 0.06, 40000, 120
    assert mu > np.sqrt(D) * eps
    sig = np.r_[np.full(K, (1 - mu) / K), np.full(D, mu / D)]
    rho = sig.copy(); rho[K:] += eps / D * np.where(np.arange(D) % 2 == 0, 1, -1)
    out = {}
    for name, alt in (("null", sig), ("alt", rho)):
        Z = []
        for _ in range(T):
            Y = [ys(rng.choice(K + D, size=M, p=p).tolist(), K, D) for p in (alt, sig, (alt + sig) / 2)]
            Z.append(Y[0] + Y[1] - 2 * Y[2])
        out[name] = np.array(Z)
    pred = M * (M - 1) / 2 * eps ** 2 / (2 * D)
    for i, nm in enumerate(["plain", "corrected"]):
        n0, a = out["null"][:, i], out["alt"][:, i]
        print(f"{nm:9s} null mean {n0.mean():9.0f} sd {n0.std():8.0f} | alt mean {a.mean():9.0f} sd {a.std():8.0f} | predicted {pred:.0f}")
    n0, a = out["null"][:, 1], out["alt"][:, 1]
    assert abs(n0.mean()) <= 3 * n0.std() / np.sqrt(T)
    assert n0.std() <= out["null"][:, 0].std() / 2
    assert abs(a.mean() - pred) <= 0.25 * pred + 3 * a.std() / np.sqrt(T)
    print("all asserts passed")
