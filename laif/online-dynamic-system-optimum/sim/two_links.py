"""Two parallel links (link 1: capacity nu, point queue; link 2: delta more free-flow time, ample capacity),
units delta = 1. Checks of Lemma 3 and of a discrete ledger version of ski rental:
  * the clairvoyant optimum (LP) of the pool relaxation equals the capped LIFO value int e min(L0, 1);
  * the LIFO ski-rental rule with clocks never moves more than the inflow, and its cost is at most e/(e-1)
    times the LP optimum (bursts, phases at capacity, three-phase and random inflows that stop).
Time is discretized with step dt; ratios carry a discretization error of order dt."""
import math, random, sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

C = math.e / (math.e - 1)

def opt_two_links(u, dt, nu):
    """Clairvoyant optimum: x_t link-1 volume, Q_{t+1} queue, s_t served; trapezoid queue cost."""
    n = len(u); c = np.zeros(3 * n); c[0:n] = -1.0
    c[n:2 * n - 1] = dt; c[2 * n - 1] = dt / 2
    A = lil_matrix((n, 3 * n))
    for t in range(n):
        A[t, n + t] = 1; A[t, t] = -1; A[t, 2 * n + t] = 1
        if t > 0: A[t, n + t - 1] = -1
    bounds = [(0, ut * dt) for ut in u] + [(0, None)] * n + [(0, nu * dt)] * n
    r = linprog(c, A_eq=A.tocsr(), b_eq=np.zeros(n), bounds=bounds, method="highs")
    assert r.status == 0
    return r.fun + sum(u) * dt

def opt_pool(e, s, dt):
    """Pool relaxation: excess e joins or is rejected (cost 1) at any time, spare s serves, holding cost 1."""
    n = len(e); c = np.concatenate([np.ones(n), np.full(n, dt), np.zeros(n)])
    A = lil_matrix((n, 3 * n))
    for k in range(n):
        A[k, k] = 1; A[k, n + k] = 1; A[k, 2 * n + k] = 1
        if k > 0: A[k, n + k - 1] = -1
    bounds = [(0, None)] * (2 * n) + [(0, sk * dt) for sk in s]
    r = linprog(c, A_eq=A.tocsr(), b_eq=np.array(e) * dt, bounds=bounds, method="highs")
    assert r.status == 0
    return r.fun

def lifo_capped(e, s, dt):
    st, tot = [], 0.0
    for k, (ek, sk) in enumerate(zip(e, s)):
        if ek > 0: st.append([k, ek * dt])
        cap = sk * dt
        while cap > 1e-15 and st:
            t = min(cap, st[-1][1]); tot += t * min((k - st[-1][0]) * dt, 1.0); st[-1][1] -= t; cap -= t
            if st[-1][1] <= 1e-15: st.pop()
    return tot + sum(m for _, m in st)

S = lambda x: max((math.e - math.exp(min(x, 1.0))) / (math.e - 1), 0.0)

def lifo_ski(u, dt, nu):
    """Ledger version of the ski-rental rule (the rule of Theorem 2 is in clock_rule.py); returns its cost. Asserts that every move is feasible (<= inflow)."""
    coh = []                                         # [initial mass, mass, clock, age]
    q = 0.0; cost = 0.0
    for ut in u:
        for c in coh: c[3] += dt
        exc = (ut - nu) * dt
        if exc > 0: coh.append([exc, exc, 0.0, 0.0])
        else:
            cap = -exc
            for c in reversed(coh):                  # spare serves the youngest cohorts first
                t = min(cap, c[1]); c[1] -= t; cap -= t
                if cap <= 0: break
            coh = [c for c in coh if c[1] > 1e-15]
        Y = 0.0; mv = 0.0
        for c in reversed(coh):                      # clock = max(age + younger ledger mass / nu)
            c[2] = max(c[2], c[3] + Y / nu)
            keep = c[0] * S(c[2])
            if c[1] > keep: mv += c[1] - keep; c[1] = keep
            Y += c[1]
        coh = [c for c in coh if c[1] > 1e-15]
        assert mv <= ut * dt + 1e-12, (mv, ut * dt)
        cost += mv
        q_new = sum(c[1] for c in coh); cost += (q + q_new) / 2 * dt; q = q_new
    return cost + q * q / (2 * nu)

def pool_instance(rng, n, dt):
    e, s, k = [], [], 0
    while k < n:
        L = rng.randint(1, int(2.5 / dt)); ex = rng.random() < 0.5; r = rng.expovariate(1.0)
        e += [r if ex else 0.0] * min(L, n - k); s += [0.0 if ex else r] * min(L, n - k); k += L
    return e + [0.0] * int(1 / dt), s + [1e3] * int(1 / dt)

def families(dt, nu):
    for rho in [0.05, 0.5, 2, 8]:
        for T in [0.3, 1, 2]:
            for T2 in [0, 0.3, 1, 3]:                # burst, phase at capacity, stop
                yield [nu * (1 + rho)] * int(T / dt) + [nu] * int(T2 / dt) + [0.0] * int((2 + (1 + rho) * T) / dt)
    for rho, sg, rho2 in [(0.05, 0.2, 5), (1, 0.8, 0.05), (5, 0.2, 1), (0.05, 0.8, 0.05)]:
        yield ([nu * (1 + rho)] * int(1 / dt) + [nu * (1 - sg)] * int(0.5 / dt) + [nu * (1 + rho2)] * int(0.5 / dt)
               + [0.0] * int(9 / dt))

def random_instance(rng, n, dt, nu):
    u, k = [], 0
    while k < n:
        L = rng.randint(1, int(1.5 / dt))
        u += [max(nu + rng.choice([-1, 1]) * rng.expovariate(1) * nu * rng.choice([0.3, 1, 4]), 0)] * L; k += L
    return u + [0.0] * int(8 / dt)

if __name__ == "__main__":
    dt = float(sys.argv[1]) if len(sys.argv) > 1 else 0.01
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 15
    rng = random.Random(3)
    for i in range(N):
        e, s = pool_instance(rng, int(6 / dt), dt)
        o, l = opt_pool(e, s, dt), lifo_capped(e, s, dt)
        assert abs(o - l) <= 1e-6 * (1 + o), (o, l)
    print("Lemma 3: pool optimum = capped LIFO value on", N, "instances")
    nu, w = 1.0, 0.0
    insts = list(families(dt, nu)) + [random_instance(rng, int(5 / dt), dt, nu) for _ in range(N)]
    for u in insts:
        o = opt_two_links(u, dt, nu)
        if o > 1e-6: w = max(w, lifo_ski(u, dt, nu) / o)
    assert w <= C + 2 * dt, w
    print("Theorem 2: %d inflows, moves always within the inflow, worst ratio %.4f (e/(e-1) = %.4f, dt = %g)"
          % (len(insts), w, C, dt))
