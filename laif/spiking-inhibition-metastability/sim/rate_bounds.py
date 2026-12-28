"""Constants of proofs/RATE.md: J, J2 (two-phase bound), J1, r*I0, explicit lower bound L, gamma_c."""
import numpy as np
from scipy.optimize import minimize, minimize_scalar, brentq
al=lambda s,a:1-np.exp(-a*s)
be=lambda s,b:np.exp(b*s)-1
def cmax(f,hi=60.):
    r=minimize_scalar(lambda s:-f(s),bounds=(0,hi),method='bounded',options=dict(xatol=1e-11)); return r.x,-r.fun
def Lam(s,p,a,b): return p*al(s,a)-(1-p)*be(s,b)
def psi(s,p,a,b,r): return -p*np.log1p(-r*al(s,a))-(1-p)*np.log1p(r*be(s,b))
def J(p,a,b,g):
    r=1/(1+g); h=lambda s:g*((1-p)*b*np.exp(a*s)-p*a*np.exp(-b*s))-(p*a-(1-p)*b)
    s=brentq(h,0,60/a); return s,psi(s,p,a,b,r)
def I0(p,a,b): s=np.log(p*a/((1-p)*b))/(a+b); return s,Lam(s,p,a,b)
def gc(p,a,b):
    s=brentq(lambda s:Lam(s,p,a,b),I0(p,a,b)[0],60); return (p*a-(1-p)*b)/((1-p)*b*np.exp(a*s)-p*a*np.exp(-b*s))
def inner(T,p,a,b,g,x0=None):
    r=1/(1+g); f=np.exp(-(1+g)*T); q=1-p
    def F(x):
        A=np.exp(-al(x[0],a)*T)-r*f*al(x[1],a); B=np.exp(be(x[0],b)*T)+r*f*be(x[1],b)
        return p*np.log(A)+q*np.log(B) if A>0 else 1e3
    x0=x0 if x0 is not None else [I0(p,a,b)[0],J(p,a,b,g)[0]]
    o=minimize(F,x0,method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-14,maxiter=4000)); return -o.fun,o.x
def J2(p,a,b,g):
    Ts=np.linspace(0,6,121); v=[inner(T,p,a,b,g)[0] if T else J(p,a,b,g)[1] for T in Ts]; k=int(np.argmin(v))
    if k==0: return 0.,v[0],None
    o=minimize_scalar(lambda T:inner(T,p,a,b,g)[0],bounds=(Ts[k-1],Ts[min(k+1,120)]),method='bounded'); return o.x,o.fun,inner(o.x,p,a,b,g)[1]
def J1(p,a,b,g):
    r=1/(1+g); j=J(p,a,b,g)[1]; ph=np.linspace(1e-4,1,2001)
    m=np.array([cmax(lambda s:psi(s,p,a,b,r)+r*(1-f)/f*Lam(s,p,a,b),30/a)[1] for f in ph]); d=np.maximum(j-m,0)
    return j-np.sum((d[1:]+d[:-1])/2*np.diff(ph))
def L(p,a,b,g):
    r=1/(1+g);q=1-p;best=0
    for s in np.linspace(1e-3,I0(p,a,b)[0]*2,300):
        x=np.linspace(0,p,400)[1:]; n=p-r*q*be(s,b); v=x*np.log(np.maximum(n,1e-300)/(p-r*al(s,a)*(p-x))); best=max(best,v.max())
    return best
if __name__=="__main__":
    print("   p   a   b   g_c |  gamma      J       J1       J2    T   | r*I0     L")
    for p,a,b in [(.8,1,1),(.6,1,1),(.8,1,2),(.55,1,1),(.6,2,1)]:
        c=gc(p,a,b)
        if a==b: assert abs(c-1)<1e-8
        for g in [.01,.1,.3,.7*c,1.3*c,3,30]:
            j=J(p,a,b,g)[1];T,j2,_=J2(p,a,b,g);j1=J1(p,a,b,g);l=L(p,a,b,g);r=1/(1+g)
            assert l<=j2+1e-9 and r*I0(p,a,b)[1]<=j+1e-12 and j2<=j1+1e-6
            assert (j2<j-1e-9)==(g<c),(p,a,b,g,j2-j)
            print(f"{p:5}{a:4}{b:4} {c:.4f} | {g:6.3f} {j:.5f} {j1:.5f} {j2:.5f} {T:.3f} | {r*I0(p,a,b)[1]:.5f} {l:.5f}")
    p=.501;g=.5;v=2*p-1;t=np.linspace(0,3,30001);print("small v0, g=.5: J2/J",J2(p,1,1,g)[1]/J(p,1,1,g)[1],"formula",g*(1/np.max(1/(1+t)-np.exp(-(1+g)*t)/(1+g))-1))
