"""Relaxed bound for the classical one-local limit: I(nu) = 2 phi(Phi^-1((1+nu)/2)) (best E[F G] for a [-1,1]
function of a Gaussian with mean nu), J(s) = I(sqrt s). (1) J concave on [0,1]? (2) kappa = max nu I(nu).
(3) sup_{s, A^2 + B^2 <= s} A (J(s) + sqrt(J(s)^2 + B^2)) / 2 vs kappa."""
import numpy as np
from scipy.stats import norm
I = lambda nu: 2 * norm.pdf(norm.ppf((1 + nu) / 2))
s = np.linspace(0, 1, 200001)[:-1]; J = I(np.sqrt(s))
d2 = np.diff(J, 2); print("J concave on grid:", bool((d2 <= 1e-12).all()), " max 2nd diff %.2e" % d2.max())
nu = np.linspace(0, 1, 2000001)[:-1]; k = nu * I(nu); print("kappa %.6f at nu %.5f t %.5f" % (k.max(), nu[k.argmax()], norm.ppf((1 + nu[k.argmax()]) / 2)))
best = 0
for ss in np.linspace(1e-4, 0.9999, 4000):
    A = np.linspace(0, np.sqrt(ss), 4001); B2 = ss - A * A; Js = I(np.sqrt(ss))
    best = max(best, (A * (Js + np.sqrt(Js ** 2 + B2)) / 2).max())
print("relaxed sup %.6f" % best)
