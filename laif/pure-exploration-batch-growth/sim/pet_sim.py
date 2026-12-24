"""Simplified version of the algorithm of reference 644 of the root README (arXiv:2502.01425, Algorithm 1) for K=2 Gaussian BAI, sigma=1, growth factor rho.
Difference to the analysed algorithm: n_r uses ln(T_r) in place of ln(rho T_r); the threshold is a stand-in.
delta enters only through L=ln(1/delta). Seed: first command-line argument (the folder output used seed 1).
Phase r: T_r = rho^r T0; uniform sampling until each arm has n_r = 32 T_r ln(2 sqrt(2 K T_r)) samples (cumulative);
empirical means -> ball radius eps_r = sqrt(2 ln(2K/p_r)/n_r), p_r = T_{r+1}^-2;
worst-case complexity over the ball T(B) = 8/max(0,|gap|-2 eps)^2 (inf = tie possible);
if T(B) <= T_r: second batch gamma_r*T(B) samples (half each arm), gamma_r = beta(tbar_r) solved by iteration;
then GLR stop: N1N2/(N1+N2) * gaphat^2 / 2 > beta(t). beta(t) = L + 3 ln(1+ln t)  (stand-in for Lemma 3.2).
Counts batches (1 per phase + 1 for each second batch). Samples are summarized by sums: only means needed.
"""
import sys
import numpy as np

K = 2


def beta(t, L):
    return L + 3 * np.log(1 + np.log(max(t, 2.0)))


def run(delta_gap, L, rho, T0=1.0, rng=None, maxphase=200):
    mu = np.array([delta_gap / 2, -delta_gap / 2])
    S = np.zeros(2); N = np.zeros(2)          # sum and count per arm
    batches = 0; r = 0
    while r < maxphase:
        Tr = T0 * rho ** r
        n_r = int(np.ceil(32 * Tr * np.log(2 * np.sqrt(2 * K * Tr))))
        # first batch: uniform until each arm has >= n_r samples
        for i in range(2):
            add = max(0, n_r - int(N[i]))
            if add > 0:
                S[i] += rng.normal(mu[i] * add, np.sqrt(add)); N[i] += add
        batches += 1
        mt = S / N
        p_r = (Tr * rho) ** -2.0
        eps = np.sqrt(2 * np.log(2 * K / p_r) / n_r)
        gap_lo = abs(mt[0] - mt[1]) - 2 * eps
        Tb = 8.0 / gap_lo ** 2 if gap_lo > 0 else np.inf
        if Tb <= Tr:
            tbar = K * n_r
            g = L
            for _ in range(30):
                g = beta(K * n_r + g * Tr, L)
            m = int(np.ceil(g * Tb / 2))        # per arm: gamma_r w_i T(B), w = 1/2
            for i in range(2):
                S[i] += rng.normal(mu[i] * m, np.sqrt(m)); N[i] += m
            batches += 1
        mh = S / N
        stat = (N[0] * N[1] / (N[0] + N[1])) * (mh[0] - mh[1]) ** 2 / 2
        if stat > beta(N.sum(), L):
            return batches, N.sum(), (np.argmax(mh) == 0)
        r += 1
    return batches, N.sum(), None


if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    reps = 30
    print("Delta  Tstar   L      rho      E[batches]  E[tau]/(T* L)  err")
    for gap in (0.5, 0.05, 0.005):
        Ts = 8 / gap ** 2
        for L in (1e2, 1e4, 1e6):
            rho_big = max(2.0, L / (64 * np.log(Ts)))
            for rho in sorted({2.0, 4.0, 16.0, 64.0, round(rho_big, 1)}):
                if rho > rho_big + 1e-9: continue
                res = [run(gap, L, rho, rng=rng) for _ in range(reps)]
                b = np.mean([x[0] for x in res]); tau = np.mean([x[1] for x in res])
                err = np.mean([x[2] is False for x in res])
                print(f"{gap:5.3f} {Ts:8.0f} {L:8.0f} {rho:8.1f} {b:9.2f} {tau/(Ts*L):12.2f} {err:6.2f}", flush=True)
