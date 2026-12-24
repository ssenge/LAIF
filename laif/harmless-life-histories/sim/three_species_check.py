"""Checks for three-species.md: averages of a prey-predator pair, exact threshold of a third species, bistable pairs."""
import numpy as np
from persistence_sim import run
rng=np.random.default_rng(5)
# 1. pair in the regime of Theorem 5: r=(.5,-1), q=1, m=6, p=2.8
r1,r2,m,p=.5,-1.,6.,2.8; e1=r1; B2=r2+p*e1; E,R=np.exp(B2),np.exp(r2); kap=m*B2/r1
assert E*np.log(E)<=1-R and r1*np.exp(r1)<=1-np.exp(r1-m*B2)
b=np.linspace(0,1,4001)*B2; ell=(b*(E+1-R-np.exp(b))).max()/(1-R); assert abs(ell-B2)<1e-9
q3=np.array([1.,1.,1.])
def year_classes(T,r3,eps=2e-3,steps=30000):
    N=2*T+1 if T>2 else 3; phi=np.zeros((1,3,N)); phi[0,:2,T-1]=1-eps; phi[0,:2,T]=eps; phi[0,2,0]=1
    K=np.zeros((1,3,3,N)); K[0,1,0,T-1]=p; K[0,0,1,:T-1]=-m/(T-1); K[0,2,1,0]=-1.
    h=np.full((1,3,N),1e-9); h[0,0,T-1::T]=e1; h[0,1,T-1::T]=B2; h[0,2]=.01
    a,lo,hi,_=run(np.array([[r1,r2,r3]]),q3,phi,K,steps,steps//2,h0=h); return a[0],run.dlog[0,2]
for r3,alive in((.19,0),(.21,1)):
    a,d=year_classes(2,r3); print("T=2 r3",r3,"averages",a.round(4),"dlog b3",d); assert (d<-1e-3)==(not alive) and abs(a[0]-.25)<.01 and abs(a[1]-.2)<.01
    assert (a[2]>1e-3)==bool(alive)
a,_=year_classes(5,.3); print("T=5 averages",a.round(4),"lower bound for x1",e1/(1+kap)); assert abs(a[0]-.1)<.01
# 2. random life histories: the inequalities, inside and outside the regime (general bound with ell)
for r1_,r2_,m_,p_ in((.5,-1,6,2.8),(2,-.1,3,1),(1.5,-.7,8,2)):
    W,N=300,6; phi=rng.dirichlet(np.full(N,.15),(W,2)); k=lambda:rng.dirichlet(np.full(N,.15),W)
    K=np.zeros((W,2,2,N)); K[:,1,0]=p_*k(); K[:,0,1]=-m_*k()
    a,_,_,_=run(np.tile([r1_,r2_],(W,1)),np.ones(2),phi,K,4000,2000,rng=rng)
    B=r2_+p_*r1_; E,R=np.exp(B),np.exp(r2_); b=np.linspace(0,1,4001)*B; L=(b*(E+1-R-np.exp(b))).max()/(1-R)
    u=a/[r1_,B]; print("random: max u2",u[:,1].max(),"max u1+u2",u.sum(1).max(),"max x2/(ell u1)",(a[:,1]/(L*u[:,0])).max(),"min x1",a[:,0].min(),">=",r1_/(1+m_*L/r1_))
    assert (a[:,1]<=L*u[:,0]*1.01).all() and (a[:,0]>=r1_/(1+m_*L/r1_)*.99).all()
    if r1_==.5: assert u.sum(1).max()<=1.01 and u[:,1].max()<=.505
# 3. Lemma 2: no web with a mutually excluding pair passes the invasion conditions at the equilibria
n=ok=0
for _ in range(200000):
    r=rng.normal(size=3); r[:2]=abs(r[:2]); q=rng.uniform(.3,2,3); C=rng.normal(size=(3,3))*2; np.fill_diagonal(C,0)
    if not (r[1]+C[1,0]*r[0]/q[0]<0 and r[0]+C[0,1]*r[1]/q[1]<0): continue
    G=np.diag(q)-np.maximum(C,0)
    if np.linalg.inv(G).min()<0 or np.linalg.eigvals(G).real.min()<=0: continue
    n+=1
    if min(r[2]+C[2,i]*r[i]/q[i] for i in(0,1))<=0: continue
    good=True; e3=r[2]/q[2]
    if r[2]>0 and max(r[i]+C[i,2]*e3 for i in(0,1))<=0: good=False
    for i in(0,1):
        if r[2]>0 and r[i]+C[i,2]*e3<=0: continue
        x=np.linalg.solve([[q[i],-C[i,2]],[-C[2,i],q[2]]],[r[i],r[2]]); assert x.min()>0
        j=1-i; good&= r[j]+C[j,i]*x[0]+C[j,2]*x[1]>0
    ok+=good
print("bistable webs",n,"passing",ok); assert n>2000 and ok==0
print("ALL OK")
