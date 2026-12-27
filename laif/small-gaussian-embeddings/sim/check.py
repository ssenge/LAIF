import numpy as np, itertools as I, sympy as sp
from scipy.linalg import null_space
def idx(n,K): return [a for a in I.product(range(K+1),repeat=n) if sum(a)<=K]
star=lambda r:r*(2*r-1)/(2-r)
gx,gw=np.polynomial.hermite_e.hermegauss(12); gw=gw/gw.sum()
def H(k,x):
    a,b=np.ones_like(x),x
    if k==0:return a
    for j in range(1,k): a,b=b,(x*b-np.sqrt(j)*a)/np.sqrt(j+1)
    return b
HV=np.array([H(k,gx) for k in range(8)])
dHV=np.array([0*gx]+[np.sqrt(k)*H(k-1,gx) for k in range(1,8)])
G0=(HV*gw)@HV.T; G1=(HV*gw)@dHV.T           # <H_a,H_b>, <H_a,H_b'> by quadrature
def tangent(M,N,K):
    """null space of g -> E[v.grad g(z_A)], v_i of degree<=K in N variables; entries by quadrature, no mode decoupling used"""
    al=idx(N,K); be=[b for b in idx(M,K+1) if sum(b)]
    C=np.zeros((len(be),M*len(al)))
    for p,b in enumerate(be):
        for i in range(M):
            for q,a in enumerate(al):
                x=1.
                for c in range(N):
                    kb=b[c] if c<M else 0
                    x*=(G1 if c==i else G0)[a[c],kb]
                    if x==0:break
                C[p,i*len(al)+q]=x
    return al,null_space(C,rcond=1e-10)
def top(M,al,Z,rho,k=1):
    A=np.array(al); lam=np.prod(np.array(rho)[None,:]**A,1)
    d=np.concatenate([lam-rho[i] for i in range(M)])
    return np.linalg.eigvalsh(Z.T@(d[:,None]*Z))[::-1][:k], d
rng=np.random.default_rng(0)
print('A. largest second-variation eigenvalue, M-dim tangent space vs N-dim')
for M,N,K in ((2,3,5),(2,4,3),(3,4,3),(1,3,5)):
    al,Z=tangent(M,N,K); aM,ZM=tangent(M,M,K); bad=0;worst=0;sgn=0;npos=0
    for t in range(60):
        rho=np.sort(rng.uniform(.05,.99,N))[::-1]
        if t%2 and M>1: rho[0]=rng.uniform(.75,.99); rho[1:]=np.sort(rng.uniform(.05,rho[0],N-1))[::-1]
        if t%5==0: rho[M]=rho[M-1]
        a=top(M,al,Z,rho)[0][0]; b=top(M,aM,ZM,rho[:M])[0][0] if ZM.shape[1] else 0.
        worst=max(worst,abs(max(a,0)-max(b,0))); pos=M>1 and rho[M-1]<star(rho[0]); npos+=pos; sgn+=(a>1e-10)!=pos
    print(f'M={M} N={N} deg<={K} dim={Z.shape[1]}: max|gain_N-gain_M|={worst:.1e}, sign mismatches with rho_M<rho_*: {sgn}/60 (unstable cases {npos})'); assert sgn==0 and worst<1e-12
print('B. bisection for boundary, rho_{M+1}=rho_M (tie, worst case)')
for M,N,K in ((2,3,5),(3,4,3)):
    al,Z=tangent(M,N,K)
    for r in (.6,.75,.9,.98):
        lo,hi=1e-3,r
        for _ in range(35):
            s=(lo+hi)/2; rho=[r]+[(r+s)/2]*(M-2)+[s]*(N-M+1)
            if top(M,al,Z,rho)[0][0]>1e-11: lo=s
            else: hi=s
        assert abs(s-star(r))<1e-6; print(M,N,r,'numeric',round(hi,7),'formula',round(star(r),7))
print('C. kernel dimension at rho_M>rho_* : expected M(M-1)/2 + (#A ties)(#B ties)')
for M,N,K,rho in ((2,3,5,[.9,.7,.5]),(2,3,5,[.9,.7,.7]),(2,4,3,[.8,.8,.8,.8]),(3,4,3,[.9,.8,.8,.8]),(2,3,5,[.9,star(.9),.3])):
    al,Z=tangent(M,N,K); A=np.array(al); lam=np.prod(np.array(rho)[None,:]**A,1)
    d=np.concatenate([lam-rho[i] for i in range(M)]); e=np.linalg.eigvalsh(Z.T@(d[:,None]*Z))
    s=rho[M-1]; ex=M*(M-1)//2+sum(abs(x-s)<1e-12 for x in rho[:M])*sum(abs(x-s)<1e-12 for x in rho[M:])
    assert (abs(e)<1e-10).sum()==ex+(s==star(.9)) and e[-1]<1e-10
    print(rho,'kernel',int((abs(e)<1e-10).sum()),'expected',ex,'max eig %.1e'%e[-1],'(last row is the boundary: one extra expected)' if s==star(.9) else '')
print('D. symbolic factorisation, m=2..9')
r=sp.symbols('r')
ok=all(sp.expand((2*r-1)*(m-r**(m-1))-(m*r**(m-1)-1)*(2-r)-(1-r)*((m+1)*sum(r**k for k in range(1,m-1))-(m-2)*(1+r**(m-1))))==0 for m in range(2,10)); assert ok; print(ok)
print('E. finite step: S(h_t)-S(h_0) for the damped flow, tensor quadrature through Hermite coefficients')
x,w=np.polynomial.hermite_e.hermegauss(60); w=w/w.sum(); X1,X2=np.meshgrid(x,x,indexing='ij'); eps=.02
Hb=np.array([H(k,x) for k in range(41)])
def vf(a,b):
    e=np.exp(-eps*(a*a+b*b)/2); return e*(1+eps)*a*b, e*(1-(1+eps)*a*a)
def flow(t,n=40):
    a,b=X1.copy(),X2.copy();h=t/n
    for _ in range(n):
        k1=vf(a,b);k2=vf(a+h/2*k1[0],b+h/2*k1[1]);k3=vf(a+h/2*k2[0],b+h/2*k2[1]);k4=vf(a+h*k3[0],b+h*k3[1])
        a=a+h/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); b=b+h/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
    return a,b
for t in (.05,.1):
    F=flow(t); D=(F[0]-X1,F[1]-X2); C=[(Hb*w)@d@(Hb*w).T for d in D]
    print('t',t,'moment check',[round(float(np.einsum('i,j,ij',w,w,f**p)),6) for f in F for p in (2,4)])
    for r1,s in ((.95,.95),(.95,.7),(.95,star(.95)+.03),(.95,star(.95)-.03)):
        L=np.outer(r1**np.arange(41),s**np.arange(41)); g=((L-r1)*C[0]**2).sum()+((L-s)*C[1]**2).sum()
        print('  rho',r1,round(s,4),'gain/t^2 %.5f'%(g/t**2),'predicted (eps=0) %.5f'%(2*r1*r1-r1-(2-r1)*s))
print('G. scalar inequality k(r^k-s)<2(r^2-s) for s>=max(2r^2-r,0+), k=3..200: ',end='')
ok=True
for rr in np.linspace(.01,.99,99):
    s=max(2*rr*rr-rr,1e-9); k=np.arange(3,201); ok&=bool(np.all(k*(rr**k-s)<2*(rr*rr-s)))
print(ok)
print('H. learned predictor (weights rho^2): encoders of Theorem 2 around the boundary rho_M^2 = rho_*(rho_1^2)')
F=flow(.05); D=(F[0]-X1,F[1]-X2); C=[(Hb*w)@d@(Hb*w).T for d in D]; r1=.95; b=star(r1**2)**.5
for s in (b-.02,b+.02):
    k1,k2=r1*r1,s*s; L=np.outer(k1**np.arange(41),k2**np.arange(41)); g=((L-k1)*C[0]**2).sum()+((L-k2)*C[1]**2).sum()
    print('  rho_1',r1,'rho_M %.4f'%s,'boundary %.4f'%b,'gain/t^2 %.5f'%(g/.05**2)); assert (g>0)==(s<b)
x=sp.symbols('x'); assert sp.expand((2*x**2-1)*(2-x)**2-(2*x-1)**2*(2-x**2)-6*(x-1)**3*(x+1))==0
print('I. Corollary 5(a): identity exact; boundaries at rho_1=.9: learned %.4f, identity %.4f'%(star(.81)**.5,star(.9)))
