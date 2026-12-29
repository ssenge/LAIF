"""Numerical test of every lemma and of Theorem 1 of ../PROOF.md on small qubit systems.
usage: check.py [Nmax]   (dense matrices of size 4^N; Nmax=5 by default)"""
import sys, itertools, numpy as np
from functools import reduce
from scipy.linalg import expm
P1=[np.eye(2,dtype=complex),np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]).astype(complex)]
nrm=lambda A: np.linalg.norm(A,2) if A.size else 0.
def op(N,d): return reduce(np.kron,[P1[d.get(i,0)] for i in range(N)])

class Sys:
    def __init__(s,N,noisy,J,f,gam):   # J: {(i,k):3x3}, f: N x 3, gam: {j:rate}; depolarising 4*gam*n_j
        s.N=N; s.noisy=sorted(noisy); q=[i for i in range(N) if i not in noisy]
        words=list(itertools.product(range(4),repeat=N)); s.words=np.array(words)
        s.W=np.array([op(N,dict(enumerate(w))).ravel() for w in words]).T/np.sqrt(2**N)
        # regions = connected components of the quiet sites
        reg=[]; left=set(q)
        while left:
            c={left.pop()}; grow=True
            while grow:
                new={k for e in J for k in e if (e[0] in c or e[1] in c)}&left; grow=bool(new); c|=new; left-=new
            reg.append(sorted(c))
        s.reg=reg; rof={i:r for r,c in enumerate(reg) for i in c}
        s.R=len(reg); s.cells=reg+[[j] for j in s.noisy]
        s.n=np.array([(s.words[:,c]!=0).any(1) for c in s.cells])*1.0   # cells x words
        s.num=s.n.sum(0); s.P=(s.n[s.R:].sum(0)==0)
        # Hamiltonian terms h_e, e=tuple of cells
        h={}
        def add(e,A): h[e]=h.get(e,0)+A
        cell=lambda i: s.R+s.noisy.index(i) if i in noisy else rof[i]
        V={}  # V[(j,al)][r]
        for (i,k),M in J.items():
            for a in range(3):
                for b in range(3):
                    if M[a][b]==0: continue
                    add(tuple(sorted({cell(i),cell(k)})),M[a][b]*op(N,{i:a+1,k:b+1}))
                    if (i in noisy)!=(k in noisy):
                        j,al,l,be=(i,a,k,b) if i in noisy else (k,b,i,a)
                        d=V.setdefault((j,al),{}); d[rof[l]]=d.get(rof[l],0)+M[a][b]*op(N,{l:be+1})
        for i in range(N):
            for a in range(3):
                if f[i][a]: add((cell(i),),f[i][a]*op(N,{i:a+1}))
        s.h=h; s.V=V; s.gam=gam
        s.beta={e:np.ptp(np.linalg.eigvalsh(A)) for e,A in h.items()}
    def ad(s,H):        # real antisymmetric matrix of i[H,.]
        I=np.eye(2**s.N); M=1j*(np.einsum('ab,bcw->acw',H,s.W.reshape(2**s.N,2**s.N,-1))-np.einsum('abw,bc->acw',s.W.reshape(2**s.N,2**s.N,-1),H))
        A=s.W.conj().T@M.reshape(4**s.N,-1); assert abs(A.imag).max()<1e-9; return A.real

RES=[0,0]; DE=[]
def test(s,T,verbose=''):
    R=s.R; nR=lambda e: all(c<R for c in e); nS=lambda e: all(c>=R for c in e)
    z=np.zeros((2**s.N,)*2,complex); add=lambda L: sum(L,z)
    HR=add(A for e,A in s.h.items() if nR(e)); HS=add(A for e,A in s.h.items() if nS(e)); Hd=add(A for e,A in s.h.items() if not nR(e) and not nS(e))
    GR,GS,Gd=s.ad(HR),s.ad(HS),s.ad(Hd)
    D=sum(4*g*s.n[R+s.noisy.index(j)] for j,g in s.gam.items())
    gl,Gu=4*min(s.gam.values()),4*max(s.gam.values())
    com=lambda A,B:A@B-B@A
    js=s.noisy; reg_of={j:set().union(*[set(s.V[k]) for k in s.V if k[0]==j]) if any(k[0]==j for k in s.V) else set() for j in js}
    sq=lambda A:-A@A                      # (ad V)^2 = -(i ad V)^2
    def Lam(der):
        best=0
        for r in range(R):
            t=0
            for j in js:
                if r in reg_of[j]:
                    S=sum(sq(s.ad(1j*com(HR,s.V[k][r]) if der else s.V[k][r])) for k in s.V if k[0]==j and r in s.V[k])
                    t+=len(reg_of[j])*nrm(S)
            best=max(best,t)
        return best
    L,L1=Lam(0),Lam(1)
    Aj={j:sum((sq(s.ad(sum(s.V[k].values()))) for k in s.V if k[0]==j),np.zeros_like(GR)) for j in js}
    w,U=np.linalg.eigh(-1j*GR); dw=w[None,:]-w[:,None]   # GR = i w ; A_s = e^{-sGR} A e^{sGR}
    x=1j*dw*T; sm=abs(x)<1e-6; xs=np.where(sm,1,x)
    f1=np.where(sm,1+x/2,(np.exp(xs)-1)/xs); f2=np.where(sm,.5+x/6,(np.exp(xs)-1-xs)/xs**2)*T
    tr=lambda A,f:(U@((U.conj().T@A@U)*f)@U.conj().T).real
    k={j:-tr(Aj[j],f2) for j in js}; A=sum(Aj.values()); K=sum(k.values()); Ab=tr(A,f1)
    n=s.num[1:]; P=s.P[1:]; Q=~P; c=slice(1,None); cut=lambda M:M[c,c]     # traceless part
    A,K,Ab,GR,GS,Gd=map(cut,(A,K,Ab,GR,GS,Gd)); D=D[1:]; kh=T*L/2
    tol=1e-7; mx=lambda M:np.linalg.eigvalsh((M+M.T)/2)[-1]; mn=lambda M:np.linalg.eigvalsh((M+M.T)/2)[0]
    res={}
    def le(name,a,b): res[name]=(a,b); assert a<=b*(1+1e-7)+tol,(name,a,b)
    # Lemma 1: commutation with every n_c
    for v in s.n[:,1:]:
        for M in (A,K,Ab): le('comm',abs(M*(v[None]-v[:,None])).max(),0)
        le('comm',abs(GR*(v[None]-v[:,None])).max(),0)
    isq=n**-.5; sc=lambda M:isq[:,None]*M*isq
    le('A<=Lam N',mx(sc(A)),L); le('-K<=kh N',mx(sc(-K)),kh); le('K<=0',mx(K),0)
    le('[K,GR]=A-Ab',abs(com(K,GR)-(A-Ab)).max(),0)
    C=Gd[:,P]; le('PaP=0',abs(C[P]).max(),0); le('GS P=0',abs(GS[:,P]).max(),0); le('C*C=A',abs(C.T@C-A[np.ix_(P,P)]).max(),0)
    cells=range(len(s.cells))
    b=max(sum(v for e,v in s.beta.items() if c in e and not nR(e)) for c in cells)
    bS=max([sum(v for e,v in s.beta.items() if c in e and nS(e)) for c in cells if c>=R])
    b2=0; prs=[]
    for j in js:
        kn=nrm(k[j])
        for e in s.beta:
            if not nR(e) and not nS(e) and set(e)&reg_of[j]: prs.append((set(e)|reg_of[j],2*kn*s.beta[e]))
    b2=max(sum(v for Y,v in prs if c in Y) for c in cells)
    G=Gd+GS; Ri=1/n
    le('form b',nrm(sc(G)),b); le('form b2',nrm(sc(com(K,G))),b2)
    TT=K*Ri; th=(2+2**.5)*b2+(1+2**.5)*kh*b; le('theta',nrm(com(TT,G)),th)
    hj=max(nrm(add(A for e,A in s.h.items() if R+i in e and not nS(e))) for i in range(len(js)))
    CR=C*Ri[P]; le('CR',nrm(CR),L**.5)
    adHd=com(GR,Gd)[:,P]*Ri[P]; le('Lam1',nrm(adHd),L1**.5)
    le('dbl',nrm((Gd@CR)[Q]),2**.5*L+2*hj*L**.5); le('GS C',nrm(GS@CR),2**.5*bS*L**.5); le('D C',nrm(D[:,None]*CR),Gu*L**.5)
    kap=mn(sc(Ab)[np.ix_(P,P)])
    if kap<1e-9: return None
    M=L1**.5+2**.5*L+(2*hj+2**.5*bS+Gu)*L**.5+2*th
    B=2*kh+(M*M/(2*kap)+2*L+th)/gl; eps=1/(2*B); nu=kap/(5*B)
    Lv=GR+Gd+GS-np.diag(D); m=len(n)
    F=np.zeros((m,m)); F[:,P]=CR; F=(F+F.T)/2
    E=np.eye(m)/2-eps*F+eps*TT
    dE=E@Lv+Lv.T@E
    le('E low',.125,mn(E)); le('E up',mx(E),.625); 
    # E' <= -eps*kappa/2, in units of eps*kappa; only counted if it stands clear of rounding
    if eps*kap>1e-11*nrm(Lv): RES[0]+=1; DE.append(-mx(dE)/(eps*kap)); assert mx(dE)<=-eps*kap/2,('dE',mx(dE),eps*kap)
    else: RES[1]+=1
    gap=-np.linalg.eigvals(Lv).real.max(); le('gap',nu,gap)
    X=expm(Lv); Y=np.eye(m)
    for t in (1,2,4,8,16):
        le('decay',nrm(X),5**.5*np.exp(-nu*t)); X=X@X
    if verbose: print(verbose,'N=%d L=%.3g L1=%.3g kap=%.3g M=%.3g nu=%.3g gap=%.4g ratio=%.3g'%(s.N,L,L1,kap,M,nu,gap,gap/nu),flush=True)
    return {q:(a/b if b else 0.) for q,(a,b) in res.items()}

if __name__=='__main__':
    Nm=int(sys.argv[1]) if len(sys.argv)>1 else 5
    rng=np.random.default_rng(1); H=np.eye(3); worst={}
    def run(pat,edges=None,J=None,f=None,T=1.,g=1.,tag=''):
        N=len(pat); no={i for i,c in enumerate(pat) if c=='x'}; edges=edges or [(i,i+1) for i in range(N-1)]
        J=J or {e:H for e in edges}; f=np.zeros((N,3)) if f is None else f
        s=Sys(N,no,J,f,{j:(g if np.isscalar(g) else g[j]) for j in no}); r=test(s,T,tag+pat)
        if r is None: print(tag+pat,'not observable (kappa=0)'); return
        for q,v in r.items(): worst[q]=max(worst.get(q,0),v)
    for p in ('xo','oxo','xoo','xox','xoxo','oxoxo','xoxox','xooo','xooox','xooxo','xxoox','oxxoo'):
        if len(p)<=Nm: run(p)
    for g in (.05,20.): run('xoxo',g=g,tag='g=%g '%g); run('xoox',g=g,tag='g=%g '%g)
    run('xooo',edges=[(0,1),(0,2),(0,3)],tag='star '); run('xooxo'[:Nm],edges=None,T=3.,tag='T=3 ')
    for it in range(24):      # adversarial: random graph, anisotropic couplings over 2.5 decades, fields, rates
        N=int(rng.integers(3,Nm+1)); pat=''.join(rng.choice(['x','o'],N)); 
        if pat.count('x') in (0,N): continue
        ed={(i,int(rng.integers(i+1,N))) for i in range(N-1)}|{(i,i+1) for i in range(N-1)}
        J={e:(rng.normal(size=(3,3)) if it%2 else np.diag(rng.normal(size=3)))*10**rng.uniform(-1.5,1) for e in ed}
        run(pat,J=J,f=rng.normal(size=(N,3))*10**rng.uniform(-1,1),T=float(10**rng.uniform(-1,1)),g=10**rng.uniform(-1.5,1.5,size=N),tag='rnd%d '%it)
    print("E' test: resolved %d, below rounding %d; smallest -max eig(E')/(eps kappa) = %.4f (must be >= 0.5)"%(*RES,min(DE)))
    print('max of left/right over all runs:'); [print('  %-12s %.4f'%kv) for kv in worst.items()]
