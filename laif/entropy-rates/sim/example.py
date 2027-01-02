"""Outside the class the exponential-time monotonicity fails: K_{k,k} plus y (joined to side A) and z (joined to side B); raise the rate of yz."""
import numpy as np
from check_outerplanar import gen, res, heat, xl
def W(k, a, eps, r):
    M = np.zeros((2*k+2,)*2); A = slice(0, k); B = slice(k, 2*k); M[A, B] = M[B, A] = a/k
    M[2*k, A] = M[A, 2*k] = eps; M[2*k+1, B] = M[B, 2*k+1] = eps; M[2*k, 2*k+1] = M[2*k+1, 2*k] = r; return M
if __name__ == "__main__":
    best = (0,)
    for k in (5, 10, 20, 50, 200):
        for a in (.3, 1, 3):
            for eps in (.03, .1, .3, 1, 3):
                U0, U1 = res(W(k, a, eps, 0)), res(W(k, a, eps, 1e3)); P0, P1 = heat(W(k, a, eps, 0)), heat(W(k, a, eps, 1e3))
                d, dt = (xl(U1, U1)/xl(U0, U0)-1), xl(P1, P1)/xl(P0, P0)-1
                if d < best[0]: best = (d, k, a, eps, xl(U0, U0), xl(U1, U1)); print("k %d a %g eps %g: Ent(U) %.9f -> %.9f ratio-1 %.2e | time 1 ratio-1 %.2e" % (k, a, eps, xl(U0, U0), xl(U1, U1), d, dt))
    assert best[0] < -1e-6

# a tree on which the mean entropy at time 1 decreases: two joined centres with 4 and 101 leaves
from scipy.linalg import expm
def H1(c, a=4, b=101, u=1272.526, v=.102875):
    n = 2 + a + b; L = np.zeros((n, n))
    for i, j, r in [(0, 1, c)] + [(0, 2 + i, u) for i in range(a)] + [(1, 2 + a + i, v) for i in range(b)]:
        L[i, j] -= r; L[j, i] -= r; L[i, i] += r; L[j, j] += r
    P = np.maximum(expm(-L), 1e-300)
    return -(P * np.log(P)).sum() / n
h0, h1 = H1(12.98687), H1(719.20471)
print("double star: H(1) =", round(h0, 6), "->", round(h1, 6)); assert h1 < .996 * h0
