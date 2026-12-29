"""Checks for PROOF.md. Units 2M=1, R0=1, nu=V0 R0^2, kappa=k R0. All asserts are floating point, not interval arithmetic."""
import numpy as np, mpmath as mp
from scipy.special import spherical_jn as j, spherical_yn as y, eval_legendre
from scipy.optimize import brentq
def h(l,x,d=False): return j(l,x,d)+1j*y(l,x,d)
def zero(l):                       # z_l: first positive zero of j_{l-1} (cos for l=0)
    if l==0: return np.pi/2
    f=lambda x:j(l-1,x); a=max(l-1,1)+.3
    while f(a)*f(a+.05)>0: a+=.05
    return brentq(f,a,a+.05)
# 1. exact amplitude |y_l(k)/j_l(K)| at the tuned well, admissible depth
for l in range(1,6):
    for k in (.05,.2,.5):
        f=lambda K,x:mp.sqrt(mp.pi/(2*x))*K(l+mp.mpf(1)/2,x)         # 50 digits: strong cancellation at resonance
        J=lambda x:f(mp.besselj,x); Y=lambda x:f(mp.bessely,x); dJ=lambda x:mp.diff(J,x); dY=lambda x:mp.diff(Y,x)
        g=lambda K:K*dJ(K)*Y(k)-k*J(K)*dY(k)
        with mp.workdps(50):
            K=mp.findroot(g,(.8*zero(l),zero(l)),solver='anderson',tol=1e-60)
            A=1/(k*abs(K*dJ(K)*(J(k)+1j*Y(k))-k*J(K)*(dJ(k)+1j*dY(k)))); B=abs(Y(k)/J(K))
        assert abs(A/B-1)<1e-6 and 0<K*K-k*k<=zero(l)**2, (l,k,K,A,B)
for k in (.05,.2,.5):              # l=0: cos K=0, |psi_0(0)|=K/k
    K=np.pi/2; assert abs(1/abs(np.cos(K)-1j*k/K*np.sin(K))-K/k)<1e-9 and K*K-k*k<np.pi**2/4
print("1 tuned wells ok; z_l^2 =",[round(zero(l)**2,4) for l in range(6)])
# 2. radial Hankel facts: E_l >= l-2k^2/(l+1), J=1/(k|h|^2), |h| bound, sign of Q_l
for l in range(1,40):
    for k in (.01,.1,1,3,10):
        H=h(l,k); 
        if not np.isfinite(H): continue
        q=1+k*h(l,k,True)/H; E,J=-q.real,q.imag
        assert E>=l-2*k*k/(l+1)-1e-7*l and E<=l+1e-7*l and abs(J*k*abs(H)**2-1)<1e-6
        assert abs(H)<=(np.e*max(1,(l+1)/(2*k)))**l/k*(1+1e-9)
        for a in (0,l/8,l/4,l/2):
            if l>=4*k: assert abs(q+a)**2-l*(l+1)+k*k+a*a<=-.75*l*(1+a)+1e-6*l*l, (l,k,a)
print("2 Hankel facts and boundary form ok")
# 3. constants in the proof of Theorem C
s=0
for l in range(1,60):
    s+=float(4*mp.pi*(2*l+1)*100*l**3*mp.mpf(l/4)**(2*l)/mp.fac2(2*l+1)**2)
assert s<50; print("3 tail sum",round(s,2),"< 50")
v=[n**1.5*np.exp(3*n/8)*(np.e**2/8)**(n-1)*(np.e/16)**(n+1) for n in range(1,60)]
assert max(v)<.0425
# 4. square wells: sup over depth in [-nu,nu] of |psi| (theta-grid) against Theorem C and A
def supsq(nu,k,nd=400):
    r=np.linspace(1e-6,1,60); c=np.cos(np.linspace(0,np.pi,61)); best=0
    L=int(3*k+12)
    for D in np.linspace(-nu,nu,nd):
        K=np.sqrt(complex(D+k*k)); 
        if abs(K)<1e-6: continue
        p=0
        for l in range(L):
            W=K*j(l,K,True)*h(l,k)-k*j(l,K)*h(l,k,True)
            p=p+(2*l+1)*1j**l*(j(l,K*r)/(k*W*1j))[:,None]*eval_legendre(l,c)
        best=max(best,abs(p).max())
    return best
def C(nu,k):
    N=int(np.ceil(max(nu**(2/3),4*k,1))); return 44*N**3.5*np.exp(3*N/8)/k*(np.e*N/(2*k))**(N-1)
for nu in (.5,1.,3,12,30):
    for k in (.2,1.,4.):
        b=supsq(nu,k); up=min(C(nu,k) if nu>=2 else 1/(1-nu/2), 1+nu/2+2*nu**2/(3**.5*(k-2*nu)) if k>2*nu else np.inf)
        assert b<=up; print(f"4 nu={nu} kappa={k}: square wells {b:.3g} <= bound {up:.3g}")
# 5. clamped threshold: tan x = tanh x
x0=brentq(lambda x:np.sin(x)*np.cosh(x)-np.cos(x)*np.sinh(x),3.5,4.4); print("5 mu_0 =",x0**2)
assert np.pi**2<x0**2<zero(2)**2
# 6. complex wells: K cot K = i k, depth |K^2-k^2|
for k in (.01,.5,1.,3.,10.):
    c=[]
    for a in np.linspace(.3,20,60):
        for b in np.linspace(-4,1,16):
            try: K=complex(mp.findroot(lambda K:K*mp.cos(K)-1j*k*mp.sin(K),mp.mpc(a,b)))
            except (ValueError,ZeroDivisionError): continue
            if abs(K)>.05 and abs(K*np.cos(K)-1j*k*np.sin(K))<1e-8: c.append((abs(K*K-k*k),K))
    d,K=min(c,key=lambda t:t[0]); assert d>=2-1e-9; print(f"6 kappa={k}: singular complex s-well |D|={d:.4f}, K={K:.4f}")
# 7. high-energy limit 1+nu/pi: first Born term at 0 for V=-nu sgn cos(k(r+x1))
rr=(np.arange(1500)+.5)/1500; u=(np.arange(1500)+.5)/750-1
for k in (5,20,80): print("7 kappa",k,"born/nu",round(float((np.abs(np.cos(k*rr[:,None]*(1+u)))*rr[:,None]).mean()),4),"-> 1/pi=.3183")
# 8. Theorem D3: feedback potential, midpoint rule in the angle t
def fb(nu,k):
    t=0.;r=0.;L=0.;dt=np.pi/2/2000                    # midpoint rule in t; V constant on each quarter period
    while r<1:
        m=t+dt/2; V=-nu*np.sign(np.sin(2*m)); tp=k-V/k*np.sin(m)**2
        r+=dt/tp; L+=V/k*np.sin(2*m)*dt/tp; t+=dt
    return np.exp(-L/2)
for nu,k in ((20,10),(50,10),(200,20),(400,30)):
    b=fb(nu,k); lo=np.exp(nu/(3*np.pi*k)*(1-np.pi/k)); assert b>=lo; print(f"8 nu={nu} kappa={k}: |psi(0)|={b:.4g} >= {lo:.4g}")
