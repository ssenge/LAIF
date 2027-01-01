"""Exact certificate for Lemma 1 (maximal matchings): for P = N_0 N_1 N_2 N_3 N_4 with
N(sig,rho) = [[0,1,0],[1,sig,rho],[1,sig,0]], first vertex free (sig_0 >= 0, rho_0 in [0,1]),
vertices 1..4 regular (rho in [0,1], sig >= 1 - rho), all Bernstein coefficients of
2 P_il P_jk - P_ik P_jl on [0,1]^10 are >= 0.  Parametrization (projective, positive scalars dropped):
  free:    sig = tau/(1-tau)            -> (1-tau) N = [[0,1-tau,0],[1-tau,tau,rho(1-tau)],[1-tau,tau,0]]
  regular: sig = (1-rho) + tau/(1-tau)  -> (1-tau) N = [[0,1-tau,0],[1-tau,(1-rho)(1-tau)+tau,rho(1-tau)],[1-tau,(1-rho)(1-tau)+tau,0]]
tau = 1 is the rank-one limit. Integer arithmetic (int64 with a proved no-overflow bound)."""
import numpy as np, itertools
NV=10; SH=(3,)*NV
def var(i):
    a=np.zeros(SH,np.int64); idx=[0]*NV; idx[i]=1; a[tuple(idx)]=1; return a
def const(c):
    a=np.zeros(SH,np.int64); a[(0,)*NV]=c; return a
def l1(p): return int(np.abs(p).astype(object).sum())
def mul(p,q):
    assert l1(p)*l1(q) < 2**62
    out=np.zeros(SH,np.int64)
    for i in zip(*np.nonzero(p)):
        src=tuple(slice(0,3-k) for k in i); dst=tuple(slice(k,3) for k in i)
        # degree check: the part of q that would be shifted past degree 2 must vanish
        tot=int(np.abs(q).sum()); kept=int(np.abs(q[src]).sum()); assert tot==kept
        out[dst]+=p[i]*q[src]
    return out
one=const(1)
def Nmat(j):  # vertex j: rho = var 2j, tau = var 2j+1
    r=var(2*j); t=var(2*j+1); omt=one-t
    mid = t if j==0 else mul(one-r,omt)+t
    Z=const(0)
    return [[Z,omt,Z],[omt,mid,mul(r,omt)],[omt,mid,Z]]
def matmul(A,B):
    return [[sum((mul(A[i][m],B[m][k]) for m in range(3)),const(0)) for k in range(3)] for i in range(3)]
P=Nmat(0)
for j in range(1,5): P=matmul(P,Nmat(j))
def bern(c):
    b=c.astype(object)
    for ax in range(NV):
        b=np.moveaxis(b,ax,0); c0,c1,c2=b[0],b[1],b[2]
        b=np.stack([2*c0, 2*c0+c1, 2*(c0+c1+c2)]); b=np.moveaxis(b,0,ax)   # times 2 per axis (positive)
    return b
# sanity: evaluate P at random points and compare with the direct float product
def evalp(p,x):
    v=p.astype(float)
    for xi in x: v=v[0]+v[1]*xi+v[2]*xi*xi
    return float(v)
rng=np.random.default_rng(0)
for _ in range(5):
    x=rng.random(NV); D=np.eye(3)
    for j in range(5):
        r,t=x[2*j],x[2*j+1]; s=t/(1-t)+(0 if j==0 else 1-r)
        D=D@np.array([[0,1,0],[1,s,r],[1,s,0]])*(1-t)
    E=np.array([[evalp(P[i][k],x) for k in range(3)] for i in range(3)])
    assert np.allclose(D,E,rtol=1e-9), (D,E)
ok=True; mins=[]
for i,j,k,l in itertools.product(range(3),repeat=4):
    if i==j or k==l: continue
    poly=mul(P[i][l],P[j][k])*2-mul(P[i][k],P[j][l])
    if not poly.any(): continue
    mn=min(bern(poly).flat); mins.append(mn)
    if mn<0: ok=False; print('NEG',i,j,k,l,mn)
print('quadruples checked:',len(mins),' all Bernstein coefficients nonnegative:',ok)
assert ok and len(mins)>0
