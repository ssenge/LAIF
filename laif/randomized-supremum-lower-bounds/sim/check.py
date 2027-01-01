"""Checks for PROOF.md. Run: nice -n 15 python check.py  (one core, under a minute)."""
import numpy as np
from math import erf, sqrt, exp
rng = np.random.default_rng(1)
Phic = lambda t: .5*(1-erf(t/sqrt(2)))

# 1. constants of Theorem A
q0 = .0623; t = q0/sqrt(2); w = .5*(.5-1.603*sqrt(q0))*t     # eta=t/sqrt n, w in units 1/sqrt n
alpha = exp(-((6-1)/sqrt(np.pi/2))**2/2)                     # P(p>6)
epsA = w*(q0-t/sqrt(2)-2*alpha)/2
print("A: eps*sqrt n >=", epsA, " divided by R=6:", epsA/6); assert epsA/6 > 5e-6

# 2. constants of the adaptive theorem
sig = 1/0.6744                                               # sigma <= sig*m
assert Phic(3/sig) < .022 and Phic(4.9/sig) < 1/1000
lam = 5e5; th32 = (2/lam)**1.5                               # n*theta^{3/2} at L = lam n^{5/3}
beta = 28.8*(1/150+1e-4)+57.6/1000+4*4.6*40**2*400*th32
print("beta", beta, " scaling-step failure", 2*(beta+.002+1/(150*.75)), "< ", 1-.1415)
assert 2*(beta+.002+1/(150*.75)) < 1-.1415
# worst case of the quadratic inequality X <= (sqrt X/4+1.25e)^2 + g  =>  X <= 3.6e^2+1.15g
for e, g in rng.random((2000, 2)):
    X = np.linspace(0, 40, 4001); ok = X <= (np.sqrt(X)/4+1.25*e)**2+g
    assert X[ok].max() <= 3.6*e*e+1.15*g+1e-9

# 3. Lemma 6 (revealment) for a genuinely adaptive rule, Hermite degree 3, symmetric tensor T, L=5, n=2
L, N = 5, 400000
def run(x):                                                  # q1 = e1; q2 in e1-perp depends on y1
    a = 2*np.arctan(x[:, 0])
    q2 = np.stack([0*a, np.cos(a), np.sin(a), .5*np.cos(3*a), 0*a+.3], 1)
    q2 /= np.linalg.norm(q2, axis=1)[:, None]
    return q2
x = rng.standard_normal((N, L)); q2 = run(x); y1 = x[:, 0]; y2 = (x*q2).sum(1)
for _ in range(5):
    A = rng.standard_normal((L, L, L)); T = sum(np.transpose(A, p) for p in
        [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)])/6
    # E[I_3(T)|y] with I_3(T)=(T(x,x,x)-3 T(I,x))/sqrt 6: same Wick polynomial at the projection a
    P = np.zeros((N, L, L)); P[:, 0, 0] = 1; P += q2[:, :, None]*q2[:, None, :]
    a = np.einsum('nij,nj->ni', P, x)
    TP = np.einsum('ijk,njk->ni', T, P)
    cond = (np.einsum('ijk,ni,nj,nk->n', T, a, a, a, optimize=True)-3*(TP*a).sum(1))/sqrt(6)
    lhs = (cond**2).mean()
    PiM = P.mean(0); rhs = 3*np.einsum('ijk,il,ljk->', T, PiM, T)
    print("revealment lemma: E E[H|y]^2 = %.3f <= %.3f (||T||^2=%.3f)" % (lhs, rhs, (T**2).sum()))
    assert lhs <= rhs*1.02

# 4. Lemma 5 (position) on a toy rule with one direction always read first: Pi<=theta on E, dim{Q=1}>=L-n/theta
L, n = 8, 2; th = 2*n/L; d = 1e-3
rules = [np.vstack([np.eye(L)[0], rng.standard_normal(L)]) for _ in range(40)]   # e1 always, one random direction
def Pi(Q):
    w, V = np.linalg.eigh(Q); S = (V*np.sqrt(w))@V.T; out = 0
    for R in rules: B = R@S; out = out+B.T@np.linalg.solve(B@B.T, B)
    return out/len(rules), (V/np.sqrt(w))@V.T
Q = np.eye(L)
for k in range(20000):
    P, Si = Pi(Q); G = Si@(th*np.eye(L)-P)@Si; w, V = np.linalg.eigh(Q+.002*G/(1+np.linalg.norm(G)/20)); Q = (V*np.clip(w, d, 1))@V.T
P, _ = Pi(Q); w, V = np.linalg.eigh(Q); E = V[:, w > d*1.01]
print("position: eig Q", np.round(w, 3), " max Pi on E", np.linalg.eigvalsh(E.T@P@E).max(), "theta", th)
assert np.linalg.eigvalsh(E.T@P@E).max() <= th+1e-2 and (w > .999).sum() >= L-n/th

# 5. identity E f(h)=1-n/M in Theorem A, max norm, M=2n
n = 64; x = rng.standard_normal((100000, 2*n)); i = np.abs(x).argmax(1); m = np.abs(x).max(1)
print("share unseen", (m*(i >= n)).mean()/m.mean(), "expected 0.5")
