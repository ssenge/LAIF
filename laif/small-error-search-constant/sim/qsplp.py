"""Single-register amplitude amplification with phases (QSP in sigma = sqrt(1-k/N)):
failure amplitude a(sigma) = sigma * b(1-sigma^2 scaled), deg b = m, phase-oracle calls = m (QSVT, final phase irrelevant).
Unitarity: |a| <= 1 for every real k in [0,N]; small error: |a(k)| <= delta at integers k=1..N; a(0)=1.
Minimize delta by LP. Prints N, m, s=m^2/N, ln(1/delta), ln(1/delta)/s (failure prob eps = delta^2)."""
import sys, numpy as np
from scipy.optimize import linprog

def recur(N, m):
    k = np.arange(1, N + 1, dtype=float); w = np.ones(N) / N
    A = []; B = []
    p_prev = np.zeros(N); p = np.ones(N); bprev = 0.0; c0 = 1.0
    for j in range(m):
        a = np.sum(w * k * p * p); q = (k - a) * p - bprev * p_prev
        b = np.sqrt(np.sum(w * q * q)); A.append(a); B.append(b)
        p_prev, p, bprev = p, q / b, b
    return A, B

def evalb(x, A, B):
    x = np.asarray(x, float); out = [np.ones_like(x)]; prev = np.zeros_like(x); bprev = 0.0
    for a, b in zip(A, B):
        nxt = ((x - a) * out[-1] - bprev * prev) / b
        prev, bprev = out[-1], b; out.append(nxt)
    return np.array(out).T   # len(x) x (m+1)

def solve(N, m, sub=8):
    A, B = recur(N, m)
    ki = np.arange(1, N, dtype=float)                       # k=N has sigma=0
    kc = np.setdiff1d(np.linspace(0, N, sub * N + 1), np.arange(0, N + 1))
    Pi = evalb(ki, A, B) * np.sqrt(1 - ki / N)[:, None]
    Pc = evalb(kc, A, B) * np.sqrt(1 - kc / N)[:, None]
    P0 = evalb([0.0], A, B)[0]
    n = m + 1
    Aub = np.block([[Pi, -np.ones((len(ki), 1))], [-Pi, -np.ones((len(ki), 1))],
                    [Pc, np.zeros((len(kc), 1))], [-Pc, np.zeros((len(kc), 1))]])
    bub = np.r_[np.zeros(2 * len(ki)), np.ones(2 * len(kc))]
    res = linprog(np.r_[np.zeros(n), 1.0], A_ub=Aub, b_ub=bub, A_eq=np.r_[P0, 0][None], b_eq=[1.0],
                  bounds=[(None, None)] * n + [(0, None)], method="highs",
                  options={"primal_feasibility_tolerance": 1e-10})
    assert res.status == 0, res.message
    return -np.log(res.x[-1])

if __name__ == "__main__":
    N = int(sys.argv[1])
    for m in map(int, sys.argv[2:]):
        L = solve(N, m); s = m * m / N
        print(N, m, round(s, 3), L, L / s, flush=True)
