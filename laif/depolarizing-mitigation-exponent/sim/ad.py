"""Inverse of single-qubit amplitude damping A_g (Kraus diag(1, sqrt(1-g)), sqrt(g)|0><1|), applied qubit-wise."""
import numpy as np
def ad_inv_1(X, g):
    I = X[0, 0] + X[1, 1]; Zc = X[0, 0] - X[1, 1]; Xc = X[0, 1] + X[1, 0]; Yc = 1j * (X[0, 1] - X[1, 0])
    Zn = (Zc - g * I) / (1 - g); Xn = Xc / np.sqrt(1 - g); Yn = Yc / np.sqrt(1 - g)
    return 0.5 * np.array([[I + Zn, Xn - 1j * Yn], [Xn + 1j * Yn, I - Zn]])
def ad_fwd_1(X, g):
    K0 = np.diag([1, np.sqrt(1 - g)]); K1 = np.array([[0, np.sqrt(g)], [0, 0]])
    return K0 @ X @ K0.T + K1 @ X @ K1.T
def ad_inv(X, m, g):
    d = 2 ** m; Y = X.astype(complex)
    for i in range(m):
        Y = Y.reshape(2 ** i, 2, 2 ** (m - i - 1), 2 ** i, 2, 2 ** (m - i - 1))
        Yt = np.moveaxis(Y, (1, 4), (4, 5)); sh = Yt.shape
        Yf = np.array([ad_inv_1(b, g) for b in Yt.reshape(-1, 2, 2)])
        Y = np.moveaxis(Yf.reshape(sh), (4, 5), (1, 4)).reshape(d, d)
    return Y
