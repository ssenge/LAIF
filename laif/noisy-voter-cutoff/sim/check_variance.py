"""Exact test of D_U/a, (2.2) and the variance bound 2.3 for every start x0."""
import numpy as np, itertools
from scipy.linalg import expm
def cyc(n): return [(i,(i+1)%n) for i in range(n)]
G={'P2':(2,[(0,1)]),'path5':(5,[(i,i+1) for i in range(4)]),'star5':(5,[(0,i) for i in range(1,5)]),'C6':(6,cyc(6)),
   'K5':(5,list(itertools.combinations(range(5),2))),'K33':(6,[(i,j) for i in range(3) for j in range(3,6)]),
   'paw+':(5,[(0,1),(1,2),(2,0),(2,3),(3,4)]),'2edges+P3':(7,[(0,1),(2,3),(4,5),(5,6)])}
def run(name,q,th):
    n,E=G[name]; A=np.zeros((n,n))
    for u,v in E: A[u,v]=A[v,u]=1
    d=A.sum(1); P=A/d[:,None]; N=q**n
    X=np.array(list(itertools.product(range(q),repeat=n))); pw=q**np.arange(n-1,-1,-1)
    L=np.zeros((N,N)); I=np.arange(N)
    for v in range(n):
        for c in range(q): L[I,I+(c-X[:,v])*pw[v]]+=th/q
        for w in range(n):
            if P[v,w]: L[I,I+(X[:,w]-X[:,v])*pw[v]]+=(1-th)*P[v,w]
    L[I,I]-=L.sum(1)
    mu=np.linalg.lstsq(np.vstack([L.T,np.ones(N)]),np.r_[np.zeros(N),1],rcond=None)[0]
    M=np.zeros((n*n,n*n))                     # killed pair generator, zero on the diagonal
    for u in range(n):
        for v in range(n):
            if u==v: continue
            M[u*n+v,u*n+v]-=2*(1-th)
            for z in range(n):
                if z!=v: M[u*n+v,z*n+v]+=(1-th)*P[u,z]
                if z!=u: M[u*n+v,u*n+z]+=(1-th)*P[v,z]
    w0=(1-th)*(q-1)*(P+P.T); phi=np.eye(q)[X]-1/q; W=np.outer(d,d)
    dt=.25; step=expm(dt*L); R=np.eye(N); Qs=expm(dt*(M-2*th*np.eye(n*n))); w=w0.ravel().copy()
    ps=expm(dt*(-(1-th)*(np.eye(n)-P)-th*np.eye(n))); p=np.eye(n)
    c=(1-np.exp(-2))/(2*q); o=dict(DU=0,gap=9e9,V=0,VU=0,Vm=0,lowU=0)
    for k in range(1,33):
        R=R@step; w=Qs@w; p=ps@p; t=k*dt
        ww=w.reshape(n,n); a2=(W*ww**2).sum(); a=a2**.5
        if a<1e-5: break
        Psi=np.einsum('uv,xua,xva->x',W*ww,phi,phi,optimize=True)
        m=np.einsum('v,xva->x',d,np.einsum('uv,xva->xua',p,phi)**2)
        EP=R@Psi; Var=R@Psi**2-EP**2; Em=mu@Psi
        o['gap']=min(o['gap'],((Em-EP-c*a2+a*m)/a2).min())
        o['V']=max(o['V'],(Var/((1+m)*a2)).max()); o['Vm']=max(o['Vm'],(mu@Psi**2-Em**2)/a2)
        r=R.mean(0); o['VU']=max(o['VU'],(r@Psi**2-(r@Psi)**2)/a2)
        if t>=1: o['DU']=max(o['DU'],abs(r-mu).sum()/2/a)
        assert Em-r@Psi>=c*a2*(1-1e-7)-1e-12
    print(f"{name:10s} q={q} th={th}: max D_U/a {o['DU']:.3f} | min slack(2.2)/a^2 {o['gap']:.4f} | Var_x0/((1+m)a^2) {o['V']:.2f} Var_mu/a^2 {o['Vm']:.2f} Var_U/a^2 {o['VU']:.2f}",flush=True)
    assert o['gap']>-1e-7
for g in G:
    for q,th in ((2,.1),(2,.5),(2,.9),(3,.3)):
        if q**G[g][0]<=300: run(g,q,th)
