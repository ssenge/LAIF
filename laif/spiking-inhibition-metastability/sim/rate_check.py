"""Checks: (1) sampler rate_is.run against a direct simulation of the potentials; (2) one-step inequality of the lower bound;
(3) tilted laws of J_T are flat in both phases and their entropy equals J_T; (4) bounded J_T as gamma -> 0; (5) gamma*J -> I0."""
import numpy as np, math
from numba import njit
from rate_is import run
from rate_bounds import *
@njit
def brute(N,p,g,tend,R,seed):
    np.random.seed(seed); NE=int(round(p*N)); c=0
    for _ in range(R):
        U=np.full(N,10**6); t=0.
        while True:
            t+=np.random.exponential()/(N*(1+g))
            if t>tend: break
            i=np.random.randint(N)
            if np.random.random()<g/(1+g): U[i]=0
            elif U[i]>0:
                U+= 1 if i<NE else -1
                U[i]=0
            if U.max()<=0: c+=1; break
    return c/R
N,p,g,te=10,.8,.3,2.5; R=400000; P=brute(N,p,g,te,R,1)
for par in [(0.,0.,0.,0.),(1.,.9,2.,1.),(0.,0.,2.3,.5)]:
    w=np.array([math.exp(-N*z[0]) if z[2] else 0. for z in (run(N,p,g,*par,k,te) for k in range(200000))])
    se=math.hypot(w.std()/len(w)**.5,(P*(1-P)/R)**.5); print("death by t: direct",round(P,5),"weighted",round(w.mean(),5),"z",round((w.mean()-P)/se,2)); assert abs(w.mean()-P)<4.5*se
rng=np.random.default_rng(0)
for _ in range(20000):
    a,b,g=rng.uniform(.2,3,3); q=rng.uniform(.01,a/(a+b)*.99); p=1-q; r=1/(1+g); s=rng.uniform(0,2*I0(p,a,b)[0]); A,B=al(s,a),be(s,b)
    if p*A<=q*B: continue
    x=rng.uniform(0,p-q*B/A); th=np.log((p-r*q*B)/(p-r*A*(p-x))); assert th>=0
    y=rng.uniform(0,x); Ui=rng.uniform(0,y); Ua=rng.uniform(0,p-y); Ra=p-y-Ua; e=np.exp(th)
    assert Ua*(e*(1-r*A)-1)+Ui*(e-1)-r*A*Ra+r*B*q*rng.uniform()<=1e-12
for p,a,b,g,T in [(.8,1,1,.2,1.3),(.6,2,1,.3,.8),(.8,1,2,2.,.5)]:
    q=1-p;v,(sA,sB)=inner(T,p,a,b,g); r=1/(1+g); f=np.exp(-(1+g)*T); H=0;NA=[];NB=[]
    for w,m in [(a,p),(-b,q)]:
        k=1-np.exp(-w*sA); Z=np.exp(-k*T)-f*r*(1-np.exp(-w*sB)); na=T*np.exp(-w*sA)*np.exp(-k*T)/Z; nb=f*r*np.exp(-w*sB)/Z
        NA.append(m*w*na);NB.append(m*w*nb);H+=m*(-w*sA*na-w*sB*nb-np.log(Z))
    print("net flow A,B",sum(NA),sum(NB),"entropy-J_T",H-v); assert max(abs(sum(NA)),abs(sum(NB)),abs(H-v))<1e-6
for g in [1e-1,1e-2,1e-4,1e-6]: print("gamma",g,"J",J(.8,1,1,g)[1],"J2",J2(.8,1,1,g)[1])
for g in [1e2,1e4]: print("gamma",g,"gamma*J/I0",g*J(.8,1,1,g)[1]/I0(.8,1,1)[1])
