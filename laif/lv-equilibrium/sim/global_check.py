"""Checks for global-convergence.md: the threshold K_loc, the constants of the proof for gamma <= 0,
and a direct minimization of Q(y)/|y|^2 over y >= -x* in random samples."""
import numpy as np
from scipy.optimize import brentq
from scipy.stats import norm
f,F=norm.pdf,norm.cdf
Fu=lambda u:(1+u*u)*F(u)+u*f(u); f1=lambda u:u*F(u)+f(u)
kap=lambda u,g:np.sqrt(Fu(u))/(Fu(u)+g*F(u))
def Kloc(g): u=brentq(lambda u:2*(1+g)*kap(u,g)**2*F(u)-1,1e-6,50); return kap(u,g),u
for g in (-.9,-.5,0,.5,.9):
    print(f"gamma={g}: K_old={1/np.sqrt(2*(1+g)):.4f} K_loc={Kloc(g)[0]:.4f} sqrt2/(1+gamma)={2**.5/(1+g):.4f}")
# Lemma 5 and the final gap
rng=np.random.default_rng(1); us=np.linspace(0,1.035,2001)
gap=f1(us)**2/Fu(us)-F(-us)*(.5+us/3/np.sqrt(2*np.pi)); assert gap.min()>1/np.pi-.25-1e-9 and Fu(1.035)>2
worst=9
for _ in range(1500):
    u=rng.uniform(.02,1.035);k=np.exp(rng.exponential(1.5))/u;s=rng.choice([0,np.exp(rng.uniform(-3,8))])
    h=np.linspace(0,12 if s==0 else min(12,(8*k+3)/s),24001);psi=f1(u)/Fu(u)
    y=np.exp(-h*h/2)*k*k*(np.exp(-u*h)*Fu((1-s*h)/k)-np.exp(u*h)*Fu((-1+psi*h-s*h)/k))
    I=((y[1:]+y[:-1])/2*np.diff(h)).sum();B=1/u+F(-u)/f(u)*(.5+u/3/np.sqrt(2*np.pi));worst=min(worst,(B-I)/B)
    assert I<=B+1e-3/u
print("Lemma 5: smallest relative slack %.3f; gap >= %.4f"%(worst,gap.min()))
# samples
def sample(S,g,K):
    p=(np.sqrt(1+g)+np.sqrt(1-g))/2;q=(np.sqrt(1+g)-np.sqrt(1-g))/2;Z=rng.standard_normal((S,S))/np.sqrt(S);G=p*Z+q*Z.T;x=np.ones(S)
    for _ in range(20000):
        d=np.maximum(1+K*(G@x),0)-x;x=x+.1*d
        if abs(d).max()<1e-11: return G,x
    return G,None
for g in (-.5,0.):
    for c in (.95,1.2):
        for S in (200,800):
            lam=[];mn=[]
            for _ in range(4 if S==200 else 2):
                K=c*Kloc(g)[0];G,x=sample(S,g,K)
                if x is None: continue
                w=-np.minimum(1+K*(G@x),0);H=np.eye(S)-K*(G+G.T)/2;A=np.flatnonzero(x>1e-9)
                e,V=np.linalg.eigh(H[np.ix_(A,A)]);lam.append(e[0]);L=2*np.linalg.norm(H,2)
                for s0 in (.01,.1,1,3):
                    for j in range(4):
                        y=np.zeros(S)
                        if j<2: y[A]=V[:,0]*(1-2*j)
                        else: y=rng.standard_normal(S)
                        y*=s0*np.sqrt(S)/np.linalg.norm(y);y=np.maximum(y,-x)
                        for _ in range(400):
                            n=y@y
                            if n<1e-16: break
                            q=(y@H@y+w@y)/n;y=np.maximum(y-(2*H@y+w-2*q*y)/L,-x)
                        n=y@y
                        if n>1e-12: mn.append((y@H@y+w@y)/n)
            print(f"gamma={g} K/K_loc={c} S={S}: smallest eigenvalue of the symmetric part on the survivors {min(lam):.3f}, smallest Q(y)/|y|^2 found {min(mn):.3f}",flush=True)
