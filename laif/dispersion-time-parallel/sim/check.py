# Checks of the inequalities used in proofs/PROOFS.md. One core, about a minute.
import math, random, numpy as np
from mpmath import mp, matrix, lu_solve, ones, eye
mp.dps = 80                                                       # G_4 has transition gaps of order 2^-64
rng = random.Random(1)

# --- path: tail of the exit time of (-k,k), i.e. hitting offset k with reflection at 0
for k in [1, 2, 3, 5, 10, 30]:
    P = np.ones(2*k+1); P[0] = P[-1] = 0      # survival, all starts
    for t in range(12*k*k+5):
        assert P.max() <= 4*math.exp(-math.pi**2*t/(8*k*k)) + 1e-12
        assert P[k] >= max(0, math.cos(math.pi/2/k))**t - 1e-12    # lower bound from the centre
        Q = np.zeros_like(P); Q[1:-1] = (P[2:]+P[:-2])/2; P = Q

# --- path: one-step inequality for the potential M (Theorem 1), exact expectation over all moves
import itertools
for _ in range(300):
    n = rng.randint(6, 14); B = rng.randint(2, 4); a = rng.randint(1, n-1); m = min(n-a, 6)
    xs = [rng.randrange(a) for _ in range(m)]; b = max(a, B)
    f = lambda b, x: math.cos(math.pi*x/2/b)
    E = 0; E2 = 0
    for mv in itertools.product((-1, 1), repeat=m):
        ys = [abs(x+d) for x, d in zip(xs, mv)]; hit = a in ys
        raw = sum(f(b, y) for y in ys); E += raw/2**m; E2 += raw**2/2**m
        zs = list(ys)
        if hit: zs.remove(a)
        new = sum(f(max(a+hit, B), z) for z in zs)
        assert new >= raw - (f(b, a) if hit and a < B else 0) - 1e-12
    M = sum(f(b, x) for x in xs)
    assert abs(E - f(b, 1)*M) < 1e-9 and E2-E*E <= m*math.sin(math.pi/2/b)**2 + 1e-9

# --- chain of cliques G_J, exact lumped chains. Types per clique i: U (to i+1), D (to i-1), O (other)
def lumped(J, target=None):
    "states (i,type) with sizes; target=(j) splits one O vertex of Q_j off as type T"
    S = {}
    for i in range(1, J+2):
        K = 2**2**i; u = 2**i if i <= J else 0; d = 2**(i-1) if i > 1 else 0
        o = K-u-d; S[i, 'U'] = u; S[i, 'D'] = d; S[i, 'O'] = o-(i == target); S[i, 'T'] = int(i == target)
    S = {k: v for k, v in S.items() if v}; ix = {k: a for a, k in enumerate(S)}
    A = matrix(len(S))
    for (i, a), s in S.items():
        link = (i+1, 'D') if a == 'U' else (i-1, 'U') if a == 'D' else None
        deg = 2**2**i-1+(link is not None)
        for b in 'UDOT':
            if (i, b) in S: A[ix[i, a], ix[i, b]] = mp.mpf(S[i, b]-(a == b))/deg
        if link: A[ix[i, a], ix[link]] = mp.mpf(1)/deg
    assert all(abs(sum(A[a, :])-1) < 1e-70 for a in range(len(S))); return S, ix, A
sub = lambda A, r, c: matrix([[A[x, y] for y in c] for x in r])
for J in [2, 3, 4]:
    N = 2**2**(J+1)
    for j in range(1, J+2):                                       # hitting one vertex of Q_j from anywhere
        S, ix, A = lumped(J, j); keep = [a for k, a in ix.items() if k != (j, 'T')]
        h = lu_solve(eye(len(keep))-sub(A, keep, keep), ones(len(keep), 1))
        assert min(h) > 0 and max(h) <= 16*N*N/2**j; r = max(h)/(mp.mpf(N)**2/2**j)
        print("J", J, "j", j, "max hitting time * 2^j/N^2 = %.3f" % r)
    S, ix, A = lumped(J)
    for j in range(1, J+1):
        out = [k for k in ix if k[0] > j]; kk = [ix[k] for k in out]; q = sub(A, kk, kk); one = ones(len(kk), 1)
        s = N*N//2**(j+3); surv = q**s*one
        B = [a for a, k in enumerate(out) if k[0] == J+1]
        assert 1-min(surv[b] for b in B) <= .25                             # psi <= 1/4
        if j >= 2 and j < J:                                      # return to B before Q_j
            mid = [a for a, k in enumerate(out) if k[0] <= J]
            g = lu_solve(eye(len(mid))-sub(q, mid, mid), sub(q, mid, B)*ones(len(B), 1))
            assert min(g) >= 1/3; print("   j", j, "min return prob %.3f" % min(g))
        if j >= 3:
            w = q**(s*2**(j-3))*one; assert min(w) >= 2.0**(-2**(j-2))/3
V = [0]
for i in range(1, 7): V.append(V[-1]+2**2**i); assert V[i] <= 2*2**2**i
leak = lambda j: 2.4*2**j/(2**2**(j+1)-1)*(1+math.log(2)*2**(j+1))
assert sum(leak(j) for j in range(3, 9)) < .004

# --- direct simulation on G_2 (n = 276)
J = 2; adj = []; off = {}; n = 0
for i in range(1, J+2):
    K = 2**2**i; off[i] = n; adj += [[b for b in range(n, n+K) if b != a] for a in range(n, n+K)]; n += K
for i in range(1, J+1):
    for e in range(2**i):                                         # U_i = first 2^i, D_{i+1} = last 2^i
        a, b = off[i]+e, off[i+1]+2**2**(i+1)-1-e; adj[a].append(b); adj[b].append(a)
def run(par, v):
    occ = [0]*n; occ[v] = 1; c3 = 256-1; early = False; best = 0
    if par:
        P = [v]*(n-1); t = 0
        while P:
            t += 1; Q = []; full = c3 == 0
            for x in P:
                x = rng.choice(adj[x]); early |= (x < off[3] and not full)
                if occ[x]: Q.append(x)
                else:
                    occ[x] = 1; c3 -= x >= off[3]
            P = Q
        return t, early
    for _ in range(n-1):
        x = v; t = 0
        while occ[x]: x = rng.choice(adj[x]); t += 1
        occ[x] = 1; best = max(best, t)
    return best, False
N = 256; R = 40
p = [run(1, off[3]) for _ in range(R)]; s = [run(0, off[3]) for _ in range(R)]
m_p, m_s = (sum(x[0] for x in z)/R/N**2 for z in (p, s)); e = sum(x[1] for x in p)/R
print("G_2: par/N^2 %.2f seq/N^2 %.2f early entrances %.2f (bound %.2f)" % (m_p, m_s, e, leak(2)))
assert m_s <= 100 and e <= leak(2)+.2
print("all checks passed")
