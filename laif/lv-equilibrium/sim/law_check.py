"""Law and rightmost eigenvalue of the linearization at the uninvadable equilibrium, against law-stability-general.md.
Growth rates are quantiles of the exponential law. The damped iteration can miss an equilibrium (counted as failed)."""
import numpy as np
from scipy.stats import norm
from scipy.optimize import brentq
rng=np.random.default_rng(7); Ph,ph=norm.cdf,norm.pdf
def solve(r,K,G,w):
    x=r.copy()
    for it in range(20000):
        n=np.maximum(r+K*(G@x),0); d=n-x; x=x+w*d
        if it%50==0:
            if abs(d).max()<1e-9: break
    return x if abs(d).max()<1e-8 else None
for g,fr,S,w,n in ((.5,.7,400,.2,25),(-.5,.7,400,.1,25),(.8,.7,400,.2,25),(-.8,.7,400,.03,8),(-.8,.9,200,.006,6),(.5,.9,400,.1,6)):
    K=fr*np.sqrt(2)/(1+g); r=-np.log(1-(np.arange(S)+.5)/S)
    F=lambda u: np.mean((1+(r*u)**2)*Ph(r*u)+r*u*ph(r*u)); P=lambda u: np.mean(Ph(r*u))
    us=brentq(lambda u: np.sqrt(F(u))/(F(u)+g*P(u))-K,1e-9,1e3); z=K*np.sqrt(F(us)); sg=1/(us*z)
    p=(np.sqrt(1+g)+np.sqrt(1-g))/2;q=(np.sqrt(1+g)-np.sqrt(1-g))/2; R=[];fail=0
    for _ in range(n):
        Gm=rng.standard_normal((S,S))/np.sqrt(S); G=p*Gm+q*Gm.T; x=solve(r,K,G,w)
        if x is None: fail+=1; continue
        A=np.flatnonzero(r+K*(G@x)>0); M=np.eye(len(A))-K*G[np.ix_(A,A)]
        ev=np.linalg.eigvals(-x[A][:,None]*M).real.max(); u=np.sqrt(S)/(K*np.linalg.norm(x))
        R.append([len(A)/S,x.mean(),x@x/S,r@x/S,u,(x@r)/(x@x),ev])
    if not R: print(g,fr,"all failed"); continue
    R=np.array(R); m=R.mean(0); e=R.std(0)/np.sqrt(len(R)); s=r*us; f1=s*Ph(s)+ph(s); b=K*K*P(us)
    pred=[P(us),sg*f1.mean(),sg**2*F(us),sg*np.mean(r*f1),us,z-b/z]
    assert R[:,-1].max()<0
    print(f"g={g} K/lim={fr} S={S} runs={len(R)} failed={fail} max Re eig over runs {R[:,-1].max():.1e}")
    for nme,a,ee,pp in zip(("|A|/S","mean x","mean x^2","mean rx","u","a"),m,e,pred): print(f"   {nme:9s}{a:.4f} +- {ee:.4f}  pred {pp:.4f}")
