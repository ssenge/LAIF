"""NUMERICAL sanity checks for PROOF.md (floating point, no proof). D=2."""
import numpy as np
from math import pi
rng=np.random.default_rng(1)
def psi(X,Y,n=199):               # torsion function of the unit square, zero outside
    k=np.arange(1,n,2); ins=(X>0)&(X<1)&(Y>0)&(Y<1)
    x=X[:,0]; y=Y[0]
    s=lambda z:np.sin(pi*np.outer(z,k))
    c=16/(pi**4*np.outer(k,k)*(k[:,None]**2+k[None,:]**2))
    return np.where(ins,s(x)@c@s(y).T,0)
k=np.arange(1,2001,2.); T2=(64/pi**6*(1/(np.outer(k,k)**2*(k[:,None]**2+k[None,:]**2)))).sum()
def weights(l):
    g=np.arange(-3,l+4); w=[]
    h=lambda X,Y:np.where((X>0)&(X<1)&(Y>0)&(Y<1),np.sin(3*pi*X)*np.sin(pi*Y)-np.sin(pi*X)*np.sin(3*pi*Y),0)
    a=np.sqrt(T2/2/8/.5)          # E=T2/2, ||g||^2=E/8, ||h||^2=1/2, g_2=-g_1
    for j in (0,1):
        X,Y=np.meshgrid((g+(j==0)/2)/l,(g+(j==1)/2)/l,indexing='ij')
        w.append(psi(X,Y)+(1-2*j)*a/l*h(X,Y))
    return w
def consts(w,l):                  # K, M, t from the squaring argument, using ALL pairs of edges
    e=[(1,0),(0,1)]; n=2*len(w[0]); F=[np.fft.rfft2(x,(n,n)) for x in w]; dis=[]; touch=[[],[]]
    for j in (0,1):
        for i in (0,1):
            C=np.fft.irfft2(F[j].conj()*F[i],(n,n))      # C[s] = sum_x w_j(x) w_i(x+s)
            for s in [(p,q) for p in range(-2,3) for q in range(-2,3)]:
                A={(0,0),e[j]}; B={s,(s[0]+e[i][0],s[1]+e[i][1])}
                if A&B:
                    if (i,s)!=(j,(0,0)): touch[j].append(C[s])
                    C[s]=-1
            dis.append(C.max())
    q0=[(x*x).sum() for x in w]
    f=lambda K:max(q0[j]-K+sum(abs(K-q) for q in touch[j]) for j in (0,1))
    K=max(dis); K=min([K]+[q for t in touch for q in t if q>K],key=f)
    S=min(x.sum() for x in w); return K,f(K),l*(l+1)*f(K)/S**2
print('T2',T2,'1/(4 T2)',1/(4*T2))
for l in (10,20,40,80,160,320):
    w=weights(l); K,M,t=consts(w,l); print(l,'min w',min(x.min() for x in w),'l^2 t',l*l*t)
# one-particle sector on an L-torus, internal space C^m, translation-invariant random line projections
def sector(w,L,l,v):
    m=len(v[0][0]); n=L*L*m; idx=lambda x,y:((x%L)*L+y%L)*m
    V={}
    for x in range(L):
        for y in range(L):
            for j,(a,b) in enumerate(v):
                u=np.zeros(n,complex); u[idx(x,y):idx(x,y)+m]+=a; q=idx(x+(j==0),y+(j==1)); u[q:q+m]+=b; V[x,y,j]=u
    H=sum(np.outer(u,u.conj()) for u in V.values()); Q=np.zeros((n,n),complex)
    for tx in range(L):
        for ty in range(L):
            U=[];c=[]
            for x in range(l+1):
                for y in range(l+1):
                    for j in (0,1):
                        if w[j][x+3,y+3]: U.append(V[(x+tx)%L,(y+ty)%L,j]);c.append(w[j][x+3,y+3])
            U=np.array(U).T; W=(U*np.array(c))@U.conj().T; Q+=W@W
    return H,Q
l,L=3,7
w=weights(l); w=[np.maximum(x,0) for x in w]; K,M,t=consts(w,l)
for _ in range(3):
    v=[]
    for j in (0,1):
        z=rng.normal(size=4)+1j*rng.normal(size=4); z/=np.linalg.norm(z); v.append((z[:2],z[2:]))
    H,Q=sector(w,L,l,v); print('squaring: min eig',np.linalg.eigvalsh(K*H@H+M*H-Q)[0],' scale',M)
# necessity tests with random weights; M needed at state = <Q>/h as h->0
w=[np.zeros((l+7,l+7)) for _ in (0,1)]
w[0][3:3+l,3:4+l]=rng.random((l,l+1)); w[1][3:4+l,3:3+l]=rng.random((l+1,l))
eta=1e-3; r=2**-.5; o=np.exp(1j*eta); z2=np.zeros(1)
H,Q=sector(w,L,l,[(np.array([r]),np.array([-o*r])),(z2,z2)]); f=np.ones(L*L)/L
h=(f@H@f).real; print('test A',(f@Q@f).real/h, .5*((w[0]-np.roll(w[0],1,0))**2).sum())
Rm=np.array([[np.cos(eta),-np.sin(eta)],[np.sin(eta),np.cos(eta)]]); a=np.array([r,0]);b=np.array([0,-r])
H,Q=sector(w,L,l,[(a,b),(Rm@a,Rm@b)]); p=(a+b)-Rm@(a+b); p/=np.linalg.norm(p); f=np.tile(p,L*L)/L
h=(f@H@f).real; print('test B',np.linalg.norm(H@f-h*f)/h,(f@Q@f).real/h,.25*(((w[0]-w[1])**2).sum()+((np.roll(w[0],1,0)-np.roll(w[1],1,1))**2).sum()))
# lower bound (a) of the main theorem, D=2
for l in (10,100,1000,10000): print('bound (a): l^2 t >=',l,l*l*l*(l+1)/(2*(np.sqrt(2*T2*(l+2.)**4)+(l+1))**2))
