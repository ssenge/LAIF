"""Checks of the inequalities in proofs/PROOFS.md on small graphs (exact or sampled)."""
import itertools, math
import numpy as np
rng = np.random.default_rng(1)

def graph(kind):
    if kind == "cycle": n = 12; E = [(i, (i+1) % n) for i in range(n)]
    elif kind == "K6xK3":
        V = list(itertools.product(range(6), range(3))); n = len(V)
        E = [(i, j) for i in range(n) for j in range(i) if (V[i][0] == V[j][0]) != (V[i][1] == V[j][1])]
    elif kind == "cube": n = 16; E = [(i, i ^ (1 << b)) for i in range(n) for b in range(4) if i < i ^ (1 << b)]
    elif kind == "star": n = 10; E = [(0, i) for i in range(1, n)]
    return n, E

def delta(n, e): d = np.zeros(n); d[e[0]] = 1; d[e[1]] = -1; return d

# 1. Main recursion: F <= S and F+S <= ((1+q)/2)^(s-U), exact second moments (Section 1)
for kind in ["cycle", "K6xK3", "cube", "star"]:
    n, E = graph(kind); m = len(E); D = np.array([delta(n, e) for e in E])
    M = np.eye(n) - D.T @ D / (2*m)
    for U in (n, 4*n):
        P = np.linalg.matrix_power(M, U)
        kap = [1.0]; W = D.T.copy()
        for a in range(2*U): W = M @ W; kap.append((W**2).sum(0).max()/2)
        q = kap[U] ** (1/(2*U))                       # kap(a) <= q^a for a <= 2U
        assert all(kap[a] <= q**a + 1e-12 for a in range(2*U))
        Y = np.zeros((n, n)); Y[0, 0] = 1.0; Y0 = Y.copy(); F = 1.0; S = 0.0
        for s in range(1, 6*U+1):
            g = np.einsum('ei,ij,ej->e', D, Y, D)
            Y = M @ Y + Y @ M - Y + (D.T * (g/(4*m))) @ D   # E[A_e Y A_e]
            if s % U == 0: Y = Y - P @ Y0 @ P; Y0 = Y.copy()
            Fn = np.trace(Y); S = q*S + F - Fn; F = Fn
            if s >= U:
                assert F <= S + 1e-12, (kind, U, s)
                assert F + S <= ((1+q)/2)**(s-U) + 1e-12
    print("recursion ok", kind)

# 2. Lemmas 7 and 8
def randreg(n, d):
    while True:
        p = rng.permutation(np.repeat(np.arange(n), d)).reshape(-1, 2)
        s = {tuple(sorted(e)) for e in p.tolist()}
        if len(s) == n*d//2 and all(a != b for a, b in s): return n, list(s)
def connected(n, E):
    A = np.eye(n)
    for i, j in E: A[i, j] = A[j, i] = 1
    return (np.linalg.matrix_power(A, n) > 0).all()
tests = [(graph("cycle"), 2), (graph("K6xK3"), 7), (graph("cube"), 4)]
while len(tests) < 8:
    G = randreg(20, 3)
    if connected(*G): tests.append((G, 3))
for (n, E), d in tests:
    I = np.array(E)
    for _ in range(2000):
        f = rng.random(n) ** rng.choice([1, 3, 10, 40]); f /= f.sum(); D2 = (f**2).sum()
        if D2 >= 2/n: assert ((f[I[:, 0]] - f[I[:, 1]])**2).sum() >= d*f.max()**3/40
    Dm = np.array([delta(n, e) for e in E]); M = np.eye(n) - Dm.T @ Dm/(2*len(E)); f = np.eye(n)
    for t in range(1, 40*n):
        f = M @ f; ret = (f**2).sum(0).max()
        assert ret <= max(2/n, math.sqrt(20*n/t)) + 1e-12
        assert ret <= (1-1/n)**(2*t) + 1/d + 1e-12
print("Nash and return bounds ok")

# 3. Parallel edges (Section 4): L1 distance stays near 2 far beyond the walk's mixing time
n = 1024; ell = 10; d = n-1+n*ell; t = d; runs = 3; L = []
for _ in range(runs):
    v = np.zeros(n); v[0] = 1; Ht = 0
    for _ in range(t):
        if rng.random() < n*ell/d: i = rng.integers(n); j = i ^ 1
        else:
            i = rng.integers(n); j = (i + rng.integers(1, n)) % n
        v[i] = v[j] = (v[i]+v[j])/2
    V = v.reshape(-1, 2).sum(1); V = V[V > 0]; L.append((abs(v-1/n).sum(), -(V*np.log2(V)).sum()))
walk = 2*(1-1/d)**t
print("multigraph t=d: E L1 ~", np.mean(L, 0)[0], "walk L1 <=", walk, "pair entropy", np.mean(L, 0)[1], "<= 4")
assert np.mean(L, 0)[1] <= 4 and np.mean(L, 0)[0] >= walk

# 4. Section 3: entropy inequalities and the reversed noise expansion
import networkx as nx
def setup(G):
    G=nx.convert_node_labels_to_integers(G); E=list(G.edges()); n=len(G)
    return n,E,np.eye(n)-nx.laplacian_matrix(G).toarray().astype(float)/(2*len(E))
# KL <= (2+log V) hel^2
r=np.exp(np.linspace(-30,30,200001)); f=r*np.log(r)-r+1; g=(np.sqrt(r)-1)**2
assert (f<=(2+np.log(np.maximum(r,1)))*g+1e-9*np.maximum(1,f)).all()

H=lambda v:-(v[v>0]*np.log(v[v>0])).sum()
def JS(a,b): return H((a+b)/2)-(H(a)+H(b))/2

for name,G in [("cycle24",nx.cycle_graph(24)),("cubic64",nx.random_regular_graph(3,64,seed=3)),("path20",nx.path_graph(20)),("lollipop",nx.lollipop_graph(8,8)),("K16",nx.complete_graph(16))]:
    n,E,M=setup(G); P=np.eye(n); S=0; out=[]; tt=[n,4*n,16*n]; exact={}
    for a in range(tt[-1]):
        Ja=2/(n*len(E))*sum(JS(P[i],P[j]) for i,j in E)
        Hn=np.mean([H(c) for c in P]); 
        P=P@M; Hn1=np.mean([H(c) for c in P])
        S+=Ja
        if a+1 in tt: exact[a+1]=(S,Hn1)
    sim={t:[] for t in tt}
    for rep in range(60):
        V=np.eye(n)
        for t in range(1,tt[-1]+1):
            i,j=E[rng.integers(len(E))]; V[[i,j]]=(V[i]+V[j])/2
            if t in sim: sim[t].append(np.mean([H(c) for c in V.T]))
    for t in tt:
        m,s=np.mean(sim[t]),np.std(sim[t])/60**.5; print(f" {name} t={t}: h={m:.3f}+-{s:.3f} sumJ={exact[t][0]:.3f} H_t={exact[t][1]:.3f}"); assert m+4*s>=exact[t][0]
# reversed noise identity: exact enumeration, path on 4 vertices, U=4, B=arbitrary nonneg matrix independent of the block
n,E,M=setup(nx.path_graph(4)); As=[]
for i,j in E:
    A=np.eye(n); A[np.ix_([i,j],[i,j])]=.5; As.append(A)
B=rng.random((n,n))*.3; u=rng.normal(size=n); u-=u.mean(); U=5
lhs=0; MU=np.linalg.matrix_power(M,U)
for w in itertools.product(As,repeat=U):
    v=u
    for A in w: v=A@v
    lhs+=((B@(v-MU@u))**2).sum()/len(As)**U
rhs=0
for s in range(U):
    us=np.linalg.matrix_power(M,s)@u
    for w in itertools.product(As,repeat=U-s):
        v=(w[0]-M)@us
        for A in w[1:]: v=A@v
        rhs+=((B@v)**2).sum()/len(As)**(U-s)
print("reversed noise:",lhs,rhs); assert abs(lhs-rhs)<1e-12
kap=(B.max()*1)*max(1,B.sum(0).max()) # |Bw|^2 <= max entry * column mass for prob. w
assert lhs<=kap*(u@u)+1e-12

print("all checks passed")
