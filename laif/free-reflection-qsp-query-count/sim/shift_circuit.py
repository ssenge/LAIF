# Check: layered psi = U_l Lam_l ... U_1 Lam_1 U_0 |0> (multiplexed rotations, m dirs) == (l+1)-query pair-carrying circuit.
import numpy as np
rng = np.random.default_rng(20270101)
def hr(n):
    A = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); Q,_ = np.linalg.qr(A); return Q
def refl(n):
    Q = hr(n); s = rng.choice([1,-1],size=n); return Q@np.diag(s)@Q.conj().T
worst = 0
for trial in range(600):
    N = rng.integers(2,5); m = rng.integers(1,8); l = rng.integers(1,7); n = rng.integers(1,6)
    Xs = [np.eye(n)] + [refl(n) for _ in range(N)]           # x_0 = identity (controlled SELECT)
    sig = [rng.integers(1,N+1,size=m) for _ in range(l)]      # letters of layer k
    th = [rng.uniform(0,2*np.pi,size=m) for _ in range(l)]
    U = [hr(m) for _ in range(l+1)]
    def sel(letters):                                          # one query: sum_c |c><c| x_{letters[c]}
        return sum(np.kron(np.outer(np.eye(len(letters))[c],np.eye(len(letters))[c]),Xs[letters[c]]) for c in range(len(letters)))
    def lam(k): return sum(np.kron(np.outer(np.eye(m)[c],np.eye(m)[c]), np.cos(th[k][c])*np.eye(n)+1j*np.sin(th[k][c])*Xs[sig[k][c]]) for c in range(m))
    # direct: psi = U_l Lam_l ... U_1 Lam_1 U_0 (e0 x I)
    e0 = np.zeros(m); e0[0]=1
    psi = np.kron((U[0]@e0)[:,None], np.eye(n))                          # (m n) x n
    for k in range(l): psi = np.kron(U[k+1],np.eye(n))@lam(k)@psi
    # pair circuit: ancilla index (b,c), total 2m ; branch b outer
    I2 = np.eye(2); Im = np.eye(m); In = np.eye(n)
    def on(M,b):  # M on branch b only
        P = np.zeros((2,2)); P[b,b]=1; return np.kron(np.kron(P,M)+np.kron(I2-P,Im),In)
    def rot(k):   # per-c branch rotation
        R = np.zeros((2*m,2*m),complex)
        for c in range(m):
            cs,sn = np.cos(th[k][c]),np.sin(th[k][c])
            for b in range(2):
                for b2 in range(2):
                    R[b*m+c,b2*m+c] = cs if b==b2 else 1j*sn
        return np.kron(R,In)
    def query(l0,l1): return sel(list(l0)+list(l1))            # branch 0 letters l0[c], branch 1 letters l1[c]
    H = np.kron(np.array([[1,1],[1,-1]])/np.sqrt(2),Im)
    Swap = np.kron(np.array([[0,1],[1,0]]),Im)
    st = np.kron(np.kron(np.array([1.,0])[:,None],(U[0]@e0)[:,None]), np.eye(n)) # 2m n x n
    st = np.kron(H,In)@st; nq = 0
    st = query([0]*m, sig[0])@st; nq+=1                        # (psi0, D1 psi0)
    for k in range(l):
        st = rot(k)@st
        st = on(U[k+1],0)@st
        if k < l-1:
            st = query(sig[k+1], sig[k])@st; nq+=1
            st = on(U[k+1],1)@st                               # branch1 -> psi_k
            st = np.kron(Swap,In)@st                           # pair (psi_k, D_{k+1} psi_k)
        else:
            st = query([0]*m, sig[k])@st; nq+=1
            st = on(U[k+1],1)@st
    st = np.kron(H,In)@st
    assert nq == l+1
    out = st[:m*n]; junk = st[m*n:]
    worst = max(worst, np.abs(out-psi).max(), np.abs(junk).max())
print("worst err", worst)
assert worst < 1e-12
