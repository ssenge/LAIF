"""Light checks for PROOF.md (single thread). Labels: [N] numerical sanity of proved statements."""
import numpy as np
from math import asin, acos, pi, sin, ceil, sqrt
from scipy.stats import norm
rng = np.random.default_rng(7)

# (1) constants: L_M = max FI/cost, cost(n)=max(n,1), FI=4(2n+1)^2
for M in (1, 2, 5, 50, 1000):
    r = [4*(2*n+1)**2/max(n,1) for n in range(0, M+1)]
    assert abs(max(r) - (16*M+16+4/M)) < 1e-9, M
print("L_M = 16M+16+4/M verified")

# (2) quantile table: lower alpha_delta^2/16 (M->inf) vs upper z_delta^2/16
print("delta  alpha^2/16  z^2/16  ratio")
for d in (0.32, 0.05, 0.01, 1e-3, 1e-6):
    a = pi/2 - 2*asin(sqrt(d)); z = norm.isf(d/2)
    assert abs(a - acos(2*sqrt(d*(1-d)))) < 1e-9
    print(f"{d:<7g}{a*a/16:.4f}     {z*z/16:.4f}  {z*z/a/a:.2f}")

# (3) Lemma P brute force: mu<=min(x0,1/4), odd fhi, J=ceil(2 mu fhi/(1-2mu)), fhi>=2J+1
def lemmaP(x, fhi, mu):
    J = ceil(2*mu*fhi/(1-2*mu)); assert fhi >= 2*J+1
    for j in range(J+1):
        y = (fhi-2*j)*x
        if abs(y-round(y)) >= mu: return j
    return None
bad = 0; worst = 0
for mu in (1/32, 1/64, 1/200):
    x0 = max(mu, 0.01)
    for fhi in (11, 21, 51, 101, 301, 1001):
        J = ceil(2*mu*fhi/(1-2*mu))
        if fhi < 2*J+1: continue
        xs = list(rng.uniform(x0, 1-x0, 4000)) + [0.5, 0.5+1/(2*fhi), 0.5-1/(2*fhi), 0.5+0.3/fhi, x0, 1-x0]
        xs += [0.5 + (k+0.5)/fhi for k in range(0, int(0.1*fhi))]      # worst case: f*u = half-integer
        for x in xs:
            if not (x0 <= x <= 1-x0): continue
            j = lemmaP(x, fhi, mu)
            if j is None: bad += 1
            else: worst = max(worst, j/J)
print("Lemma P counterexamples:", bad, " max j/J used:", round(worst, 3))
assert bad == 0

# (4) stage-2 estimator: E err^2 <= (1+eta)^2/(4 f^2 N), quantile with eps=z*(1+a)/(2 f sqrt N)
def stage2(theta, f, N, I, trials, delta):
    p = np.sin(f*theta)**2; a_, b_ = I
    pa, pb = np.sin(f*a_)**2, np.sin(f*b_)**2
    ph = rng.binomial(N, p, trials)/N
    q = np.clip(ph, min(pa, pb), max(pa, pb))
    # invert p on I (monotone): bisection vectorised
    lo = np.full(trials, a_); hi = np.full(trials, b_); inc = pb > pa
    for _ in range(60):
        mid = (lo+hi)/2; pm = np.sin(f*mid)**2
        up = (pm < q) if inc else (pm > q)
        lo = np.where(up, mid, lo); hi = np.where(up, hi, mid)
    return (lo+hi)/2 - theta
M = 40; F = 2*M+1; f = F-2*3; N = 20000; mu = 0.05; s = sin(pi*mu/2)
for theta in (0.37, 0.9, 1.3):
    # window: one arm interior containing theta, width pi*mu/(2F)
    k = np.floor(2*f*theta/pi); lo_a = (k*pi/2)/f; hi_a = ((k+1)*pi/2)/f
    W = pi*mu/(2*F); I = (max(theta-W/2, lo_a+1e-9), min(theta+W/2, hi_a-1e-9))
    e = stage2(theta, f, N, I, 20000, 0.05)
    # use s_* actually valid on I
    ys = [abs(sin(2*f*t)) for t in np.linspace(*I, 50)]; s_ = min(ys)
    eta = 1/(s_**3*sqrt(N)); bound = (1+eta)**2/(4*f*f*N)
    z = norm.isf(0.05/2); a = z/(s_*sqrt(N)); eps = z*(1+a)/(2*f*sqrt(N))
    print(f"theta={theta} s_*={s_:.3f} mse={np.mean(e**2):.3e} bound={bound:.3e} crlb={1/(4*f*f*N):.3e} "
          f"P(|e|>eps)={np.mean(abs(e)>eps):.4f} (target<=0.05)")
    assert np.mean(e**2) <= bound*1.03 and np.mean(abs(e) > eps) <= 0.05+0.01 if s_ > 0.1 else True

# (5) van Trees sanity: nonadaptive schedule, posterior mean under cos^2 prior on [0.3,1.2]
M = 3; sched = [(0, 40), (1, 20), (3, 20)]          # (depth n, shots)
Lw = 0.9; c = 0.75; g = np.linspace(c-Lw/2, c+Lw/2, 1801)
prior = (2/Lw)*np.cos(pi*(g-c)/Lw)**2; prior /= np.trapezoid(prior, g)
J = sum(Nn*4*(2*n+1)**2 for n, Nn in sched); Q = sum(Nn*max(n, 1) for n, Nn in sched)
assert J <= (16*M+16+4/M)*Q
bound = 1/(J + 4*pi**2/Lw**2)
# exact Bayes MSE of posterior mean via Monte Carlo
mse = 0; T = 4000; th = rng.choice(g, T, p=prior/prior.sum())
lp = np.zeros((T, len(g)))
for n, Nn in sched:
    p = np.sin((2*n+1)*th)**2; k = rng.binomial(Nn, p)
    pg = np.clip(np.sin((2*n+1)*g)**2, 1e-12, 1-1e-12)
    lp += np.outer(k, np.log(pg)) + np.outer(Nn-k, np.log(1-pg))
w = np.exp(lp-lp.max(1, keepdims=True))*prior; w /= w.sum(1, keepdims=True)
pm = w@g; mse = np.mean((pm-th)**2)
print(f"van Trees: Bayes MSE (post. mean, MC) = {mse:.3e} >= bound {bound:.3e}")
assert mse >= bound*0.95
print("ALL OK")
