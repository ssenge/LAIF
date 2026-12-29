"""Limit problem. mu_n: -psi''+s psi=mu psi/s, psi(0)=0 (marginal sector, lambda=mu e^{+-i pi/3}/2).
lam0(s): lowest real rate on operators |y|^s u(x), from t psi''+2s psi'=(t^2-mu)psi, mu=2 lam e^{i pi/3}."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.linalg import eigh
def mus(n=4000,R=14):
    # variable s=r^2 grid-free check: Laguerre basis s e^{-as} L_k
    from numpy.polynomial.laguerre import laggauss
    K=40;a=1.6;x,w=laggauss(120);s=x/(2*a)
    P=np.array([[1.0]*len(x)]);L=[np.ones_like(x),2-x]          # L_k^{(1)}
    for k in range(1,K):L.append(((2*k+2-x)*L[k]-(k+1)*L[k-1])/(k+1))
    dL=[np.zeros_like(x),-np.ones_like(x)]
    for k in range(1,K):dL.append(((2*k+2-x)*dL[k]-L[k]-(k+1)*dL[k-1])/(k+1))
    f=np.array([s*l for l in L]); df=np.array([l+s*(2*a*d)-a*s*l for l,d in zip(L,dL)])
    W=w/(2*a); n=np.sqrt(np.arange(1,K+2.))[:,None]; f/=n; df/=n
    return eigh((df*W)@df.T+(f*W*s)@f.T,(f*W/s)@f.T,eigvals_only=True)[:6]
def ratio(lam,s):
    mu=2*lam*np.exp(1j*np.pi/3); T=9.; e=1-2*s; t0=-24.
    # tau=log t: psi_tautau = -(2s-1) psi_tau + t(t^2-mu) psi
    fn=lambda tau,y:[y[1],e*y[1]+np.exp(tau)*(np.exp(2*tau)-mu)*y[0]]
    r=solve_ivp(fn,[np.log(T),t0],[1+0j,-T**1.5+0j],rtol=1e-10,atol=1e-14,method='DOP853').y[:,-1]
    if abs(e)<1e-12: return r[0]/r[1]-t0+1j*np.pi/6
    B=r[1]/e*np.exp(-e*t0); A=r[0]-r[1]/e
    return A/B*np.exp(-1j*np.pi*e/6)
def lam0(s,g=np.linspace(-.05,1.5,60)):
    v=[ratio(l,s).imag for l in g]
    return [brentq(lambda l:ratio(l,s).imag,g[i],g[i+1]) for i in range(len(g)-1) if v[i]*v[i+1]<0 and abs(v[i]-v[i+1])<50]
if __name__=="__main__":
    m=mus(); print("mu",m,"Re lambda",m/4)
    for s in (.5,.4,.3,.2,.1): print(s,lam0(s))
