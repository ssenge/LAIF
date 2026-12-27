"""Checks for Proposition 2 and Theorem 1."""
import numpy as np, sympy as sp

# Proposition 2: exact for one copy, numerical for two
q = (sp.sqrt(73)-3)/16; Z = [-3,-1,1,3]; noise = {-2:q, 0:1-2*q, 2:q}
P = sp.Matrix(4, 4, lambda i, j: noise.get(Z[j]-(1 if Z[i] > 0 else -1), 0)); p0 = sp.Matrix([[q/2,(1-q)/2,(1-q)/2,q/2]])
assert sp.simplify(p0*P-p0) == sp.zeros(1, 4)
S = (P+sp.Matrix(4, 4, lambda i, j: p0[j]*P[j,i]/p0[i]))/2; lam = (13+sp.sqrt(73))/48; z = sp.Matrix(Z)
assert all(sp.simplify(e) == 0 for e in S*z-lam*z)
def spectrum(P, p):
    d = np.sqrt(p); A = d[:,None]*P/d[None]; return np.sort(np.linalg.eigvalsh((A+A.T)/2))[::-1]
Pn, pn, l = np.array(P, float), np.array(p0, float)[0], float(lam)
for n in (1, 2):
    s = spectrum(Pn, pn) if n == 1 else spectrum(np.kron(Pn, Pn), np.kron(pn, pn))
    assert np.allclose(s[1:n+1], l) and s[n+1] < l-.05; print("Proposition 2, copies", n, "spectrum", s[:4].round(4))

# Theorem 1
def world(lq,rho,L,n=1201,linear=False,it=400):
    y=np.linspace(-L,L,n); dx=y[1]-y[0]; q=lambda u:np.exp(lq(u)); p=q(y); p/=p.sum()*dx
    m=rho*y
    for k in range(it):
        Q=q(y[None]-m[:,None]); Q/=Q.sum(1,keepdims=True)   # rows: x -> law of z' on the grid
        for _ in range(30 if k<it-1 else 400): p=p@Q; p/=p.sum()*dx
        J=(p*dx)[:,None]*Q; back=(y@J)/J.sum(0); res=m+back-2*rho*y
        c=np.sqrt((res**2*p).sum()*dx)
        if linear or c<1e-11: break
        m=m-.5*res
    d=np.sqrt(p*dx); A=d[:,None]*Q/d[None]; w,U=np.linalg.eigh((A+A.T)/2)
    w=w[::-1]; v2=(y**2*p).sum()*dx; kurt=(y**4*p).sum()*dx/v2**2
    lin=y*d/np.sqrt(v2); f=U[:,-2]; return dict(y=y,p=p*dx,m=m,Q=Q,res=c,top=w[1:4],r2=(f@lin)**2,kurt=kurt,low=w[-1])
sech=lambda u:-np.log(2*np.cosh(np.pi*u/2))
gauss=lambda u:-u*u/2
root=lambda u:-2*np.sqrt(1+u*u)
for name, lq in (("sech", sech), ("exp(-2 sqrt(1+x^2))", root)):
    for rho in (.05, .1, .3, .5, .7):
        r = world(lq, rho, 20 if rho > .5 else 14, it=900 if rho > .5 else 400)
        assert r['res'] < 1e-10 and abs(r['top'][0]-rho) < 1e-4 and r['r2'] > 1-1e-6 and r['top'][1] < .9*rho and r['kurt'] > 3.2
        print(name, "rho", rho, "largest values of S", r['top'].round(4), "kurtosis", round(r['kurt'], 3))
for rho in (.1, .3, .5):
    r = world(sech, rho, 14, linear=True); assert r['top'][0] > rho+1e-3
    print("linear dynamics, sech noise, rho", rho, "largest value of S", r['top'][0].round(4))
g = world(gauss, .3, 8, linear=True); assert abs(g['top'][0]-.3) < 1e-6 and g['r2'] > 1-1e-8
