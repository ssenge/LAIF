"""Numerical support for PROOF.md (equal star, edge length 1). Floating point, no certified enclosures."""
import numpy as np
from math import *
from scipy.integrate import quad
from scipy.optimize import brentq, minimize, minimize_scalar
from scipy.linalg import eigh_tridiagonal, eigvalsh
P4=pi*pi/4

def logder(pieces, lam):
    """pieces from leaf to hub [(length, value)], Neumann leaf. Returns F=-(d/dy)log u at hub, y=dist from leaf; None if u has a zero."""
    p=0.0
    for L,v in pieces:
        if L<=0: continue
        e=lam-v
        if e>1e-13:
            k=sqrt(e); t=k*L-atan(p/k)
            if t>=pi/2-1e-15: return None
            p=-k*tan(t)
        elif e<-1e-13:
            k=sqrt(-e); r=p/k; T=tanh(k*L)
            if 1+r*T<=0: return None
            p=k*(r+T)/(1+r*T)
        else:
            if 1+p*L<=0: return None
            p=p/(1+p*L)
    return -p
def bis(f,a,b,n=60):
    for _ in range(n):
        m=(a+b)/2
        if f(m): a=m
        else: b=m
    return (a+b)/2
def dval(pc,lo=0,hi=None):
    hi=hi or 200+max(v for _,v in pc)
    return bis(lambda l: logder(pc,l) is not None,0,hi)
def nval(pc): return bis(lambda l:(lambda F:F is not None and F<0)(logder(pc,l)),0,dval(pc))
def phase_F(pc,lam):
    """F allowing zeros of u (needed between d1 and d2 on edge 1)."""
    u,w=1.0,0.0
    for L,v in pc:
        e=lam-v
        if e>0: k=sqrt(e);c,s=cos(k*L),sin(k*L); u,w=u*c+w*s/k,-k*u*s+w*c
        else: k=sqrt(max(-e,1e-26));c,s=cosh(k*L),sinh(k*L); u,w=u*c+w*s/k,k*u*s+w*c
    return -w/u
def star(edges):
    d=sorted(dval(e) for e in edges)
    def pos1(l):
        F=[logder(e,l) for e in edges]
        return None not in F and sum(F)<0
    l1=bis(pos1,0,d[0])
    if d[1]-d[0]<1e-11: return l1,d[0],d
    e1=min(edges,key=dval); top=d[1]
    # second Dirichlet-at-hub eigenvalue of the lowest edge may lie below d[1]
    def usgn(l):
        u,w=1.0,0.0
        for L,v in e1:
            e=l-v
            if e>0: k=sqrt(e);c,q=cos(k*L),sin(k*L); u,w=u*c+w*q/k,-k*u*q+w*c
            else: k=sqrt(max(-e,1e-26));c,q=cosh(k*L),sinh(k*L); u,w=u*c+w*q/k,k*u*q+w*c
        return u<0
    gr=np.linspace(d[0]+1e-9*(1+d[0]),d[1],120)
    for a,b in zip(gr[:-1],gr[1:]):
        if usgn(a) and not usgn(b): top=bis(usgn,a,b); break
    l2=bis(lambda l:sum(phase_F(e,l) for e in edges)<0,d[0],top)
    return l1,l2,d
def step(c,M,a=1.0): return [(a-c,M),(c,0.0)]
def g(M):
    h=lambda c:-(dval(step(c,M))-nval(step(c,M)))
    cs=np.linspace(.02,.98,49); i=int(np.argmin([h(c) for c in cs]))
    r=minimize_scalar(h,bounds=(max(.001,cs[i]-.02),min(.999,cs[i]+.02)),method='bounded',options={'xatol':1e-9})
    return -r.fun,r.x

def main():
    # (1) explicit constant of Theorem 6
    def Rfac(M):
        m=sqrt(M);kp=sqrt(P4+M);km=sqrt(P4-M)
        smax=quad(lambda y:(cos(m*y)/cos(m))**2,0,1)[0]; smin=quad(lambda y:(cosh(m*y)/cosh(m))**2,0,1)[0]
        rmax=1/quad(lambda x:(sin(kp*x)/kp)**2,0,1)[0]; rmin=1/quad(lambda x:(sin(km*x)/km)**2,0,1)[0]
        return smax/smin*rmax/rmin*(P4+M)/(P4-M)
    print("M*(n):",{n:round(brentq(lambda M:Rfac(M)-(n-1)**2,1e-6,2.4),4) for n in(3,4,5,10)}, "R(0.5),R(0.6)",Rfac(.5),Rfac(.6))
    # (2) uniqueness of the cut, inequality of Lemma 4
    def U(M):
        m=sqrt(M);kp=sqrt(P4+M);km=sqrt(P4-M)
        q=cosh(m)**2*(1+sin(2*km)/(2*km))/2
        b=acos(sqrt(q))/kp if q<1 else 0
        return (P4-M)*b/cosh(m)-M*pi**2/(pi**2-M)
    print("U(M):",[(M,round(U(M),4)) for M in(.1,.3,.4,.5,.6)])
    # cut unique for larger M: number of sign changes of h'
    for M in(.5,3,10,40,200):
        cs=np.linspace(.005,.995,200);h=np.array([dval(step(c,M))-nval(step(c,M)) for c in cs]);s=np.sign(np.diff(h))
        print("M",M,"g,c",g(M),"slope sign changes",int((s[1:]!=s[:-1]).sum()))
    # (3) large M: explicit inequality at M=30
    def large(M,th=2.2):
        m=sqrt(M)
        A=1+P4/M-nval(step(th/m,M))/M
        kD=brentq(lambda k:k*th-(pi-asin(k)),.5,.999999)
        w=pi/m; leafpc=[(w,0.0),(1-w,M)]
        return A,kD**2,1-dval(leafpc)/M
    for M in(25,30,40): print("large M",M,large(M))
    # (4) crossing: best potentials for n=3
    def gapcuts(c,M):
        l1,l2,d=star([step(min(max(x,0),1),M) for x in c]); return l2-l1
    def leaf(M):
        best=(0,)
        def G(z):
            w,e=z
            if not(0<w<1 and 0<=e<w): return 0
            E=[[(e,M),(w-e,0.0),(1-w,M)],[(1,M)],[(1,M)]]
            l1,l2,_=star(E);return l1-l2
        for w in np.linspace(.1,.95,18):
            for e in(0.0,.05):
                v=-G((w,e)); 
                if v>best[0]:best=(v,w,e)
        r=minimize(G,best[1:],method='Nelder-Mead');return -r.fun,r.x
    rng=np.random.default_rng(1)
    def hubbest(M,k=8):
        b=(0,)
        for x0 in [np.array([.9,.3,.3]),np.array([1.,.1,.1]),np.array([1.,.5,.5])]+[rng.random(3) for _ in range(k)]:
            r=minimize(lambda c:-gapcuts(c,M),x0,method='Nelder-Mead',options={'maxiter':150,'xatol':1e-5,'fatol':1e-8})
            if -r.fun>b[0]:b=(-r.fun,np.clip(r.x,0,1).round(4))
        return b
    for M in(.4,1,3,5,6,8,10,30): print("n=3 M",M,"sym",round(g(M)[0],6),"hub-cuts",hubbest(M,3),"well in one edge",leaf(M))

    # crossing for n = 3 within the well-in-one-edge family
    f=lambda M:leaf(M)[0]-g(M)[0]
    a,b=5.0,6.0
    for _ in range(8):
        c=(a+b)/2
        if f(c)<0:a=c
        else:b=c
    print('crossing (n=3) between',a,b)
if __name__=='__main__': main()
