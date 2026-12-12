"""Construction of the proof of Theorem 2: b(x) = prod_q (1 - x/z_q) * prod_{c_i > W} (1 - x/c_i).
c_i: zeros of T_D(1 - 2x/N), C(x) = (D/pi) arccos(1 - 2x/N); F = C + s E(x/s); local density g = min(1, F');
G(x) = int_0^x g, n = floor(G(W)), z_q = ceil(G^{-1}(q - 1/2)). Asserts: z_q distinct integers, z_q = q on the
saturated block, b(0) = 1 with positive zeros, (1 - x/N) b(x)^2 <= 1 on a fine grid of [0, N].
Prints the rate ln(1/max_k (1 - k/N) b(k)^2) / s, the excess max_{x >= A} ln|b(x)| + s/2, and m / sqrt(N s)."""
import sys, numpy as np

def build(N, D, umax):
    s = D * D / N
    c = N / 2 * (1 - np.cos(np.pi * (np.arange(1, D + 1) - 0.5) / D))
    nC = int(round((D / np.pi) * np.arccos(1 - 2 * s * umax / N)))           # n_C = round(C(s u*))
    W = N / 2 * (1 - np.cos(np.pi * nC / D))                                  # W = C^{-1}(n_C)
    rho = lambda u: (2 / np.pi) * np.arcsin(np.minimum(1, np.sqrt(0.25 / np.maximum(u, 1e-300))))
    v = np.linspace(0, W, int(64 * W) + 2)[1:]
    Cp = (D / np.pi) / np.sqrt(v * (N - v))
    Fp = Cp + rho(v / s) - 1 / (np.pi * np.sqrt(v / s))                      # F' = C' + eta(v/s)
    g = np.minimum(1.0, Fp)
    assert g.min() > 0
    G = np.concatenate([[0], np.cumsum(0.5 * (g[1:] + g[:-1]) * np.diff(v))]); v = v[:len(G)]
    n = int(np.floor(G[-1]))
    y = np.interp(np.arange(1, n + 1) - 0.5, G, v)
    z = np.ceil(y - 1e-9)
    assert np.all(np.diff(z) >= 1), "local zeros not distinct"
    A = int(np.floor(s / 4))
    assert np.all(z[:A] == np.arange(1, A + 1)), "saturated block"
    return s, z, c[nC:], W, A

def logb(x, z, cb):
    x = np.atleast_1d(x)[:, None]
    with np.errstate(divide="ignore"):
        return np.log(np.abs(1 - x / z[None, :])).sum(1) + np.log(np.abs(1 - x / cb[None, :])).sum(1)

if __name__ == "__main__":
    N, D, umax = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    s, z, cb, W, A = build(N, D, umax)
    m = len(z) + len(cb)
    zs = set(z.astype(int))
    k = np.array([k for k in range(1, N) if k not in zs], float)
    lk = np.concatenate([logb(k[i:i + 2000], z, cb) for i in range(0, len(k), 2000)])
    xs = np.linspace(0, N, 8 * N + 1)[1:-1]
    lc = np.concatenate([logb(xs[i:i + 2000], z, cb) for i in range(0, len(xs), 2000)])
    cont = lc + 0.5 * np.log(1 - xs / N)
    assert cont.max() <= 1e-9, cont.max()
    grid = lk + 0.5 * np.log(1 - k / N)
    exc = lc[xs >= A].max() + s / 2
    print(f"N {N} D {D} s {s:.1f} m {m} m/sqrt(Ns) {m/np.sqrt(N*s):.4f} rate {-2*grid.max()/s:.4f} "
          f"excess {exc:.2f} (ln N {np.log(N):.1f}) max_cont {np.exp(cont.max()):.2e}")
