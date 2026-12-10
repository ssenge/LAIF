# Test conditional independence used in Claim 8 of the one-local bound (E[XaXb|Xu=s] = mu_{u,s}^2),
# for the threshold rule X_v = sign(x_v - lam * sum_{w~v} x_w / sqrt(D)) on the D-regular tree.
import numpy as np
rng = np.random.default_rng(0); D = 3; lam = 1.0; N = 2_000_000
xu = rng.normal(size=N); xa = rng.normal(size=N); xb = rng.normal(size=N); xc = rng.normal(size=N)   # u's neighbours a, b, c
na = rng.normal(size=(N, D-1)).sum(1); nb = rng.normal(size=(N, D-1)).sum(1)  # other neighbours of a, b
Xu = np.sign(xu - lam*(xa+xb+xc)/np.sqrt(D))
Xa = np.sign(xa - lam*(xu+na)/np.sqrt(D)); Xb = np.sign(xb - lam*(xu+nb)/np.sqrt(D))
for s in [1, -1]:
    m = Xu == s
    mu = np.mean(Xu[m]*Xa[m]); mu2 = np.mean(Xa[m]*Xb[m])
    print('sigma', s, 'mu', round(mu, 4), 'mu^2', round(mu**2, 4), 'E[XaXb|Xu]', round(mu2, 4), '+- ~', round(2/np.sqrt(m.sum()), 4))
print('edge corr', round(np.mean(Xu*Xa), 4))
