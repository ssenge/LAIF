"""Plain against waiting neurons in small trained ReLU networks (scikit-learn digits, 8 x 8 pixels), currents scaled layer by layer by the largest training activation."""
import numpy as np, warnings
from sklearn.datasets import load_digits
from sklearn.model_selection import train_test_split
from sklearn.neural_network import MLPClassifier
warnings.filterwarnings('ignore'); X, y = load_digits(return_X_y=True); X = X/16
TS = (4, 8, 16, 32, 64, 128, 256)
for depth in (2, 6, 10):
    res = {k: [] for k in ('plain', 'half', 'wait')}; ann = []; err = {k: [] for k in res}
    for seed in range(5):
        a, b, ya, yb = train_test_split(X, y, test_size=.3, random_state=seed, stratify=y)
        m = MLPClassifier((48,)*depth, max_iter=300, random_state=seed).fit(a, ya); ann.append(100*m.score(b, yb)); W, B, h, s = [], [], a, 1.
        for w, c in zip(m.coefs_[:-1], m.intercepts_[:-1]): h = np.maximum(h@w+c, 0); q = h.max(); W.append(w*s/q); B.append(c/q); s = q
        W.append(m.coefs_[-1]*s); B.append(m.intercepts_[-1])
        ref = b
        for w, c in zip(W[:-1], B[:-1]): ref = np.clip(ref@w+c, 0, 1)
        for kind in res:
            acc, er = [], []
            for T in TS:
                if kind == 'wait':
                    n = b*T
                    for w, c in zip(W[:-1], B[:-1]): n = np.clip(np.floor(n@w+T*c+1e-9), 0, T)
                else:
                    N = [np.zeros((len(b), w.shape[1])) for w in W[:-1]]
                    for t in range(1, T+1):
                        n = b*t
                        for l, (w, c) in enumerate(zip(W[:-1], B[:-1])): N[l] += n@w+t*c+.5*(kind == 'half') >= N[l]+1-1e-9; n = N[l]
                acc.append(100*np.mean((n@W[-1]+T*B[-1]).argmax(1) == yb)); er.append(np.abs(n/T-ref).mean())
            res[kind].append(acc); err[kind].append(er)
    print(f'depth {depth}: ReLU network {np.mean(ann):.1f} %; T = {TS}')
    for k in res: print(f'  {k:5} accuracy', np.round(np.mean(res[k], 0), 1), ' mean rate error in the last layer', np.round(np.mean(err[k], 0), 4), flush=True)
