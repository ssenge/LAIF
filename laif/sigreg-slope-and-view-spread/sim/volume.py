# Theorem 2: minimize J over maps with the symmetry of the square, on a (log r, theta) grid of the first quadrant; f2(r,th)=f1(r,pi/2-th). T=inf, B=inf, d=2.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, time
t0=time.time()
al,eta,P0=.3,3.,1e-3
nt=48; dth=np.pi/2/nt; th=(np.arange(nt)+.5)*dth
def sm(x): x=np.clip(x,1e-9,1-1e-9); a=np.exp(-1/x); b=np.exp(-1/(1-x)); return a/(a+b)
def afun(th,R): e=np.minimum(th,np.pi/2-th); return R*R+(1-R*R)*sm((e-al/2)/(al/2))
tq,cq=np.polynomial.legendre.leggauss(24); tq=3.5*(tq+1); cq=3.5*cq; w=cq*np.exp(-tq**2/2); g=np.exp(-tq**2/2)
ua=np.pi/2*(np.arange(12)+.5)/12                        # quadrant of directions is enough, signs by symmetry
xi=np.stack([np.outer(tq,np.cos(ua)).ravel(),np.outer(tq,np.sin(ua)).ravel()]); W=np.repeat(w,12)/12; g=np.repeat(g,12)
def run(R):
    # radial cell edges: log spaced; the jump of the weight at r=R is taken sharp (the layer dl=R P0 is far below the grid)
    ed=np.r_[0,np.geomspace(R/60,R,26),np.geomspace(R,14,60)[1:]]; r=(ed[1:]+ed[:-1])/2; nr=len(r)
    a=afun(th,R); wt=np.where(r[:,None]<R,P0,a[None]*np.exp(-r[:,None])/r[:,None])
    m=wt*(r*np.diff(ed))[:,None]*dth; Z=4*m.sum(); m=m/Z*4                 # quadrant carries mass 1
    N=nr*nt; id_=np.arange(N).reshape(nr,nt); I=[];Jc=[];V=[]
    def add(i,j,c): 
        for p,q,s in ((i,i,1),(j,j,1),(i,j,-1),(j,i,-1)): I.append(p);Jc.append(q);V.append(s*c)
    res=(r[1:]-ed[1:-1])[:,None]/wt[1:]+(ed[1:-1]-r[:-1])[:,None]/wt[:-1]   # series resistance across a face
    cr=ed[1:-1][:,None]*dth/res*4/Z; add(id_[:-1].ravel(),id_[1:].ravel(),cr.ravel())
    ct=.5*(wt[:,1:]+wt[:,:-1])*(np.diff(ed)/r)[:,None]/dth*4/Z; add(id_[:,:-1].ravel(),id_[:,1:].ravel(),ct.ravel())
    cd=wt[:,-1]*np.diff(ed)/r/(dth/2)*4/Z; I.append(id_[:,-1]);Jc.append(id_[:,-1]);V.append(cd)   # f1=0 at th=pi/2
    L=sp.csc_matrix((np.concatenate(V),(np.concatenate(I),np.concatenate(Jc))),(N,N)); M=m.ravel()
    lu=sl.splu(sp.csc_matrix(eta/2*L+sp.diags(3.*M)))   # implicit step for (eta/d) L f1 + M G1 = 0, d=2
    swap=id_[:,::-1].ravel(); f=.8*np.minimum(np.repeat(r,nt)/R,1)*np.where(np.tile(th,nr)<np.pi/2-al/2,1,.3)
    for it in range(1500):
        A=np.outer(f,xi[0]);B=np.outer(f[swap],xi[1]); cA,sA,cB=np.cos(A),np.sin(A),np.cos(B); ph=M@(cA*cB)
        G=4*((-sA*cB)*xi[0])@(W*(ph-g))*1.0            # d/df1 of 2 sum W (ph-g)^2, both coordinates by symmetry counted once
        gr=eta/2*(L@f)+M*G; s=lu.solve(gr); f-=s
        if abs(s).max()<1e-7: break
    D=2*(W*(ph-g)**2).sum(); D0=2*(W*(1-g)**2).sum(); E=2*f@(L@f)
    F=f.reshape(nr,nt); d1=(F[3]/r[3]*np.cos(th)).sum()*dth*4/np.pi
    idn=-2*(M*f*G).sum()                                      # E f.G(f), sign: must equal -eta/2 * E|Df|^2
    print('R %.4f it %d  J %.4f < D(0) %.4f  E|Df|^2 %.4f  identity 2/eta*(-E f.G) %.4f  d1f1(0) %.3f  det*R^2 %.4f  eta^2 p(0) det %.3g  p(0) %.2e  min f1 %.1e t %.0fs'%(R,it,eta/4*E+D,D0,E,2/eta*idn,d1,(d1*R)**2,eta**2*P0/Z*d1**2,P0/Z,f.min(),time.time()-t0),flush=True)
for R in (.1,.05,.025,.0125,.006,.003,.0015):
    if time.time()-t0<38: run(R)
