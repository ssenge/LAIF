"""Dynamics for convergence-general.md: (a) gamma = 0, half of the rates 0, the others uniform on [0,1]; (b) weak correlation;
(c) K slightly above K_loc, starts chosen from G. Prints |x(t)-x*|/sqrt S. One matrix per case."""
import numpy as np
rng=np.random.default_rng(3); S=600
def el(g):
    p=(np.sqrt(1+g)+np.sqrt(1-g))/2;q=(np.sqrt(1+g)-np.sqrt(1-g))/2;Z=rng.standard_normal((S,S))/np.sqrt(S);return p*Z+q*Z.T
def eq(B,r):
    x=r.copy()
    for _ in range(60000):
        d=np.maximum(r+B@x,0)-x;x=x+.08*d
        if abs(d).max()<1e-12: return x
def run(B,r,x0,T,xs,dt=.02):
    l=np.log(x0);out=[];t=0;nxt=[0,T/4,T/2,T]
    while nxt:
        x=np.exp(l)
        if t>=nxt[0]-1e-9: out.append(np.linalg.norm(x-xs)/S**.5);nxt.pop(0)
        b=r+B@x;h=min(dt,.2/abs(b).max());h=min(h,nxt[0]-t) if nxt and nxt[0]>t else h
        l=np.maximum(l+b*h-np.log1p(x*np.where(abs(b)>1e-9,np.expm1(b*h)/np.where(b==0,1,b),h)),-700);t+=h
    return out
one=np.ones(S)
def show(name,B,r,starts,T=400):
    xs=eq(B,r)
    if xs is None: print(name,"no equilibrium found");return
    for s,x0 in starts(xs).items(): print(name,s,"distance at t=0,T/4,T/2,T:"," ".join("%.1e"%v for v in run(B,r,x0,T,xs)),flush=True)
typ=lambda xs:{"x=1":one,"uniform[0.1,3]":rng.uniform(.1,3,S)}
show("(a) K=1.2",1.2*el(0),np.where(rng.random(S)<.5,0,rng.random(S)),typ)
for g in (-.1,.1): show(f"(b) gamma={g} K=1.15",1.15*el(g),one,typ)
for g,K in ((0,.7908),(-.5,1.1355)):
    B=1.03*K*el(g)
    def adv(xs):
        A=xs>1e-9;v=np.zeros(S);v[A]=np.linalg.eigh(-(B+B.T)[np.ix_(A,A)])[1][:,0]
        return {"top eigenvector":np.maximum(xs+.3*S**.5*v,1e-6),"survivors 1e-20, absent 50":np.where(A,1e-20,50.),"log-uniform":np.exp(rng.uniform(-40,5,S))}
    show(f"(c) gamma={g} K=1.03 K_loc",B,one,adv)
