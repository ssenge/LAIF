"""Checks of Proposition 5 (alternating chain), Theorem 2, Proposition 6 and the uniform-noise remark of ../PROOF.md."""
import itertools, numpy as np
from functools import reduce
from scipy.linalg import expm
from check import Sys, P1
s2=1/2**.5; S1=[s2*np.array([[0,1,0],[1,0,1],[0,1,0]],complex),s2*np.array([[0,-1j,0],[1j,0,-1j],[0,1j,0]]),np.diag([1,0,-1]).astype(complex)]
L=lambda i,a,l: reduce(np.kron,[S1[a] if k==i else np.eye(3) for k in range(l)])
for l in range(1,7):      # run of l nontrivial quiet sites; e = number of outer noisy neighbours
    out=[]
    for e in (2,1,0):
        M=sum((L(i,a,l)+L(i+1,a,l))@(L(i,a,l)+L(i+1,a,l)) for i in range(l-1) for a in range(3))+np.zeros((3**l,)*2)
        if e>0: M=M+sum(L(0,a,l)@L(0,a,l) for a in range(3))
        if e>1: M=M+sum(L(l-1,a,l)@L(l-1,a,l) for a in range(3))
        m=np.linalg.eigvalsh(M)[0]; out.append(m/l)
        assert m>=l-1e-9 if e else (m>=l/2-1e-9 or l<=2)
    print('run length',l,'min/l for 2,1,0 outer noisy neighbours:',np.round(out,4))
# Theorem 2 (4.1), Proposition 6, isotropic Heisenberg chain J=1
def t_first(f,target,hi):      # first t with f(t)<=target; f monotone in both uses (contraction)
    top,hi,lo=hi,1/16,0.
    while f(hi)>target and hi<top: lo,hi=hi,2*hi
    for _ in range(14):
        m=(lo+hi)/2; lo,hi=(lo,m) if f(m)<=target else (m,hi)
    return hi
for pat in ('xooo','xoxo','xoox','xxxx','xooxx'):
    for Gam in (.5,6.):
        N=len(pat); no=[i for i in range(N) if pat[i]=='x']; k=len(no); g=Gam/3/k
        s=Sys(N,set(no),{(i,i+1):np.eye(3) for i in range(N-1)},np.zeros((N,3)),{j:g for j in no})
        D=sum(4*g*s.n[s.R+i] for i in range(k)); G=s.ad(sum(s.h.values()))-np.diag(D)
        trel=t_first(lambda t:np.linalg.norm(expm(t*G)[1:,1:],2),.5,400.)
        up=np.zeros((2**N,)*2,complex); up[0,0]=1; r0=(s.W.conj().T@up.ravel()).real; r0[0]=0; eta=.1
        dist=lambda t:.5*abs(np.linalg.eigvalsh((s.W@(expm(t*G)@r0)).reshape(2**N,-1))).sum()
        tm=t_first(dist,eta,400.)
        bnd=sum(pat[i]!=pat[i+1] for i in range(N-1))
        a,b,c=3*N/(8*Gam),3*(1-2*eta)*N/(4*Gam),((1-2*eta)*(N-k)/(4*bnd) if bnd else 0)
        print(pat,'Gamma=%g t_rel %.3f >= %.3f | t_mix(up) %.3f >= %.3f, %.3f'%(Gam,trel,a,tm,b,c)); assert trel>=a and tm>=b and tm>=c
        if bnd: # (4.2): Lambda from the 8 J^2 per quiet-noisy bond, p_j <= 2
            Lam=max([sum(8*sum(pat[q]=='o' for q in (j-1,j+1) if 0<=q<N) for j in (r[0]-1,r[-1]+1) if 0<=j<N) for r in s.reg]); assert trel>=1/(2*Lam**.5)
# Theorem 2 with X = H, random two-body couplings and fields without symmetry; uniform-noise remark
rng=np.random.default_rng(5); nrm2=lambda A:np.linalg.norm(A,2)
for it in range(10):
    N=3+it%2; no=list(range(N)) if it<5 else sorted(rng.choice(N,2,replace=False).tolist()); Gam=float(10**rng.uniform(-1,1))
    w=rng.random(len(no))+.05 if it>=5 else np.ones(len(no)); g=Gam/3*w/w.sum()
    s=Sys(N,set(no) if len(no)<N else set(range(1,N)),{(i,i+1):rng.normal(size=(3,3)) for i in range(N-1)},rng.normal(size=(N,3))*(it%3),{})
    n=(s.words!=0).T*1.0; D=4*sum(gj*n[j] for gj,j in zip(g,no)); H=sum(s.h.values()); G=s.ad(H)-np.diag(D)
    f=lambda t:np.linalg.norm(expm(t*G)[1:,1:],2)
    F=sum(np.linalg.norm([(s.W.conj()[:,(s.words==[a+1 if q==i else 0 for q in range(N)]).all(1)].T@H.ravel()).item().real for a in range(3)])/2**(N/2) for i in range(N))
    c0=(s.W.conj().T@H.ravel()).real/2**(N/2); hs=[np.linalg.norm(c0[(n[i]*n[i+1]>0)&(n.sum(0)==2)]) for i in range(N-1)]; assert nrm2(H)>=max(F,sum(hs)/(2*3**.5*4))-1e-9
    if f(2000.)>.5: print('t_rel > 2000, skipped'); continue
    trel=t_first(f,.5,2000.); c=(s.W.conj().T@H.ravel()).real; X=lambda v:np.linalg.norm((s.W@v).reshape(2**N,-1),2)
    a=3*(c@c)/(8*Gam*max((n[j]*c)@(n[j]*c) for j in no)); eta=.1
    E,U=np.linalg.eigh(H); u=U[:,np.argmax(abs(E))]; r0=(s.W.conj().T@np.outer(u,u.conj()).ravel()); r0[0]=0; G2=-s.ad(H)-np.diag(D)
    dist=lambda t:.5*abs(np.linalg.eigvalsh((s.W@(expm(t*G2)@r0)).reshape(2**N,-1))).sum()
    tm=t_first(dist,eta,4000.); b=3*(1-2*eta)*X(c)/(4*Gam*max(X(n[j]*c) for j in no))
    up=(.75*np.log(2)*N/Gam*(1+2e-4),.75*N/Gam*np.log(N*np.log(2)/(2*eta**2))) if len(no)==N else (np.inf,np.inf)
    print('X=H N=%d noisy %s Gamma=%.2f: %.3f >= t_rel %.3f >= %.3f | %.3f >= t_mix(eigenstate) %.3f >= %.3f'%(N,no,Gam,up[0],trel,a,up[1],tm,b)); assert a<=trel<=up[0] and b<=tm<=up[1]
