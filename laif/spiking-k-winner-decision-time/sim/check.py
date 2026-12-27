"""Checks for proofs/PROOFS.md. Exact formulas (mpmath) plus short Monte Carlo runs. Fixed seeds."""
import itertools, math
import numpy as np
from mpmath import mp, mpf, binomial, sqrt, log, pi, exp
mp.dps = 50
def kl(x, p): return (x*log(x/p) if x else 0) + ((1-x)*log((1-x)/(1-p)) if x < 1 else 0)
def pair(a, b):
    a, b = mpf(a), mpf(b); rho = sqrt(a*b)+sqrt((1-a)*(1-b))
    return dict(rho=rho, lam=-2*log(rho), J=kl(a,b)+kl(b,a), g=sqrt(a*(1-b)/(b*(1-a))),
                q=sqrt(a*b*(1-a)*(1-b))/rho**2, y=sqrt(a*b)/rho)
def pmf(T, p): p = mpf(p); return [binomial(T,m)*p**m*(1-p)**(T-m) for m in range(T+1)]
def eT(T, a, b):
    A, B = pmf(T,a), pmf(T,b); s = mpf(0); up = mpf(1)      # up = P(Bin(b) >= m)
    for m in range(T+1): s += A[m]*(up-B[m]/2); up -= B[m]
    return s
def M(T, n, k, a, b):
    """exact error of counting with uniform tie-breaking, rates a (k times), b (n-k times)"""
    A, B = pmf(T,a), pmf(T,b); ok = mpf(0); gt = mpf(1); lt = mpf(0)
    for m in range(T+1):
        ge = gt; gt = gt-A[m]
        ok += (ge**k-gt**k)*lt**(n-k)
        for u in range(1,k+1):
            for v in range(1,n-k+1):
                ok += binomial(k,u)*A[m]**u*gt**(k-u)*binomial(n-k,v)*B[m]**v*lt**(n-k-v)/binomial(u+v,u)
        lt += B[m]
    return 1-ok
def Pi(T, n, k, a, b):
    A, B = pmf(T,a), pmf(T,b); best = mpf(0); lo = mpf(0); up = mpf(1)
    for m in range(T+1):
        lo += A[m]; best = max(best, min(1,k*lo)*min(1,(n-k)*up)); up -= B[m]
    return best
PAIRS = [('.6','.5'),('.9','.5'),('.05','.02'),('.99','.5'),('.7','.3'),('.52','.5')]

# 1 brute-force Bayes error over all count vectors = M (uniform prior on the k-subsets)
for n,k,T,(a,b) in [(2,1,3,PAIRS[0]),(3,1,3,PAIRS[1]),(3,2,2,PAIRS[2]),(4,2,2,PAIRS[4])]:
    A,B = pmf(T,a),pmf(T,b); W = list(itertools.combinations(range(n),k)); s = mpf(0)
    for c in itertools.product(range(T+1),repeat=n):
        s += max(mp.fprod(A[c[i]] if i in w else B[c[i]] for i in range(n)) for w in W)
    assert abs(1-s/len(W)-M(T,n,k,a,b)) < mpf(10)**-40
print("1 brute-force Bayes error equals exact formula")

# 2 finite two-sided bounds, 3 pair bounds, Fano (Theorem 4), order bound
c0 = (1-exp(-1))**2/2; r = []; f = 0
for a,b in PAIRS:
    p = pair(a,b); v = min(mpf(a)*(1-mpf(a)), mpf(b)*(1-mpf(b)))
    assert v*p['J'] <= p['lam'] <= p['J']/2 and p['q'] <= mpf(1)/4+mpf(10)**-40
    assert abs(kl(p['y'],mpf(a))+kl(p['y'],mpf(b))-p['lam']) < mpf(10)**-40
    for T in (1,2,5,20,60):
        e = eT(T,a,b)
        assert p['rho']**(2*T)/(4*sqrt(T)) <= e <= p['rho']**(2*T) and e >= exp(-T*p['J'])/4
        for n,k in ((2,1),(5,2),(12,1),(12,11),(40,3)):
            m, P = M(T,n,k,a,b), Pi(T,n,k,a,b); K = k*(n-k)
            assert c0*P <= m <= (T+1)*P and e <= m+mpf(10)**-40 and m <= K*e+mpf(10)**-40
            r.append(m/P)
            fano = 1-(T*p['J']+log(2))/log(K+1)          # Theorem 4: error >= every delta <= fano
            if fano > 0: assert m >= fano; f += 1
            if m <= mpf(1)/16: assert T*p['J'] >= (log(1/m)+log(K))/4
print("2 finite bounds hold; M/Pi in [%.3f, %.3f]; Theorem 4 checked at %d non-vacuous points" % (min(r),max(r),f))

# 3 exact asymptotics
for a,b in PAIRS[:3]+PAIRS[4:5]:
    p = pair(a,b); out = []
    for T in (int(8/p["lam"]), int(40/p["lam"])):
        e = eT(T,a,b); lead = (p['g']+1)/(2*(p['g']-1))*p['rho']**(2*T)/sqrt(4*pi*p['q']*T)
        out += [float(e/lead), float(M(T,5,2,a,b)/(6*e))]
    print("3", a, b, "e_T/lead, M/(6e_T) at lambda*T=8,40:", ["%.4f"%x for x in out])
    assert abs(out[2]-1) < abs(out[0]-1)+1e-9 and out[1] <= out[3] <= 1
p = pair('.9','.5'); assert abs(M(400,5,2,'.9','.5')/(6*eT(400,'.9','.5'))-1) < 1e-3

# 4 three rates: upper bound over all admissible assignments, counting rule, n=3, by enumeration
R = ['.3','.45','.7']; T = 6; tab = {x:[float(z) for z in pmf(T,x)] for x in R}
best = max(float(eT(T,x,y)) for x in R for y in R if x > y)
for k in (1,2):
    for w in itertools.product(R,repeat=3):
        s = sorted(w,reverse=True)
        if s[k-1] == s[k]: continue
        err = 0.
        for c in itertools.product(range(T+1),repeat=3):
            win = [c[i] for i in range(3) if w[i] >= s[k-1]]; los = [c[i] for i in range(3) if w[i] < s[k-1]]
            lo, hi = min(win), max(los)                  # correct set drawn: 0, 1 or a fair tie-break
            g = 0. if hi > lo else 1. if hi < lo else 1/math.comb(win.count(lo)+los.count(lo), win.count(lo))
            err += (1-g)*math.prod(tab[w[i]][c[i]] for i in range(3))
        assert err <= 2*best+1e-12
print("4 three-rate upper bound holds")

# 5 circuits
rng = np.random.default_rng(1)
def algorithm1(S, m, B, k):
    """Algorithm 1 of [1]; returns first set of exactly k simultaneous output spikes"""
    T,n = S.shape; V = np.zeros((T+2,n)); O = np.zeros((T+2,n),int)
    for t in range(1,T+2):
        h = V[max(0,t-m):t]
        x = np.maximum((h>1e-9).sum(0)-m*(h<=-1+1e-9).sum(0),0)
        O[t] = (B-1)*O[t-1]+x >= B
        if O[t].sum() == k: return frozenset(np.flatnonzero(O[t]))
        if t <= T: V[t] = S[t-1]-(O[t].sum()-O[t])/k
    return None
def ranking_circuit(S, k):
    """slot by slot: V[t,i,j] charge of h_ij, H[t] hidden spikes, outputs read at time T+2"""
    T,n = S.shape; V = np.zeros((T+3,n,n),int); H = np.zeros((T+3,n,n),bool); O = np.zeros((T+3,n),bool)
    first = np.triu(np.ones((n,n),bool),1)
    for t in range(1,T+3):
        w = V[max(0,t-T):t].sum(0)                      # memory window of T slots
        H[t] = (w > 0) | ((w == 0) & first); np.fill_diagonal(H[t], False)
        O[t] = H[t-1].sum(1) >= n-k                     # one slot of delay per layer
        if t <= T: V[t] = S[t-1][:,None]-S[t-1][None,:]
    return frozenset(np.flatnonzero(O[T+2]))
def top_counts(S, k): return frozenset(sorted(range(S.shape[1]), key=lambda i:(-S[:,i].sum(),i))[:k])
for n,k,T in ((2,1,4),(3,1,3),(3,2,3),(4,2,2)):         # every input
    for x in itertools.product((0,1),repeat=n*T):
        S = np.array(x).reshape(T,n); assert ranking_circuit(S,k) == top_counts(S,k)
n,k,a,b,m,B = 5,2,.6,.3,60,18; W = frozenset(range(k)); y = float(pair(a,b)['y']); s = math.ceil(B/y); hit = bad = cb = 0
for _ in range(6000):
    S = (rng.random((m,n)) < np.r_[[a]*k,[b]*(n-k)]).astype(int); c = S[:s].sum(0)
    o = algorithm1(S,m,B,k); bad += o != W; top = frozenset(np.flatnonzero(c >= B))
    if len(top) == k and top != W: hit += 1; assert o == top
    q = ranking_circuit(S,k); cb += q != W
    assert q == top_counts(S,k)
assert hit > 20 and cb < bad
print("5 Algorithm 1 (B=%d, m=%d): error %.4f, event F %d times, always the wrong set; counting circuit error %.4f" % (B,m,bad/6000,hit,cb/6000))

# 6 best tuning of the race circuit: upper bound on its exponent relative to lambda
for a,b in PAIRS[:5]:
    p = pair(a,b); f = max(min(x*p['lam']/p['y'], kl(x,mpf(a))) for x in [p['y']*i/400 for i in range(1,401)])/p['lam']
    assert f < 1; print("6", a, b, "race exponent / lambda <= %.3f ; lambda/J = %.3f" % (f, p['lam']/p['J']))

# 7 sequential rule
a,b,n,k = .7,.4,4,2; p = pair(a,b); J,g = float(p['J']),float(p['g'])
for d in (.05,1e-4,1e-12):
    De = math.ceil(math.log(2*k*(n-k)/d)/(2*math.log(g))); N = 1500; ts = []; er = 0
    for _ in range(N):
        X = np.cumsum(rng.random((3000,n)) < np.r_[[a]*k,[b]*(n-k)],0); o = np.sort(X,1)
        t = int(np.argmax(o[:,n-k]-o[:,n-k-1] >= De)); assert t > 0
        ts.append(t+1); er += X[t,:k].min() < X[t,k:].max()
    lb = ((1-2*d)*math.log((1-d)/d))/J
    print("7 delta=%g error %.4f mean time %.1f, lower bound %.1f, fixed-time ln(1/d)/lambda %.1f" % (d,er/N,np.mean(ts),lb,math.log(1/d)/p['lam']))
    assert er/N <= d+3*math.sqrt(d/N)+1e-9 and np.mean(ts) >= lb
print("ALL CHECKS PASSED")
