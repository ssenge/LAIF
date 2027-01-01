import numpy as np
from math import *
from scipy.linalg import eigh
rng=np.random.default_rng(7); Phi=lambda t:.5*(1+erf(t/sqrt(2)))
# constants, recomputed from the statements
t=.04405; w=.0498*t; al=exp(-(5/sqrt(pi/2))**2/2); q=((.5-2*.0498)/sqrt(1+pi/2))**2
e=(q-2*al-t/sqrt(2))/2*w/6; print('A N',e,'S',e/2/sqrt(2),'det',32/(1.7e-6)); assert e>5e-6
b=28.8/150+28.8*2e-5+.0576+18.4*640000*(4e-6)**1.5; g=b+.0012+1/112.5
print('7b beta',b,'1-2g',1-2*g,'TV',.2/sqrt(2)); assert 1-2*g>.2/sqrt(2) and b<.352
print('7a',.375-(1-Phi(3*.6744))-.001001, 'B',1/(3000*54*(1+.3990/.6744)),'G0',1-Phi(4.9*.6744))
print('C',44*60000*3*sqrt(8)*710,'S',2*2e10*2**(11/6),'idx',5e5*2**(5/3))
print('C beats [K] only for n >',(1.5e11/22400)**6,' A (S) beats [K] n>',(1/(700*1.7e-6))**2)
# Lemma 6: sharpest T, by generalized eigenvalues; adaptive, discontinuous rules
def lem6(L,n,rule,N=150000):
    x=rng.standard_normal((N,L)); q=rule(x); P=np.einsum('nji,njk->nik',q,q); a=np.einsum('nij,nj->ni',P,x); Pi=P.mean(0)
    r1=eigh((a.T@a)/N,Pi+1e-9*np.eye(L),eigvals_only=True)[-1]
    iu=[(i,j) for i in range(L) for j in range(i,L)]; B=np.zeros((L*L,len(iu)))
    for c,(i,j) in enumerate(iu): B[i*L+j,c]=B[j*L+i,c]=1 if i==j else 1/sqrt(2)
    Z=(a[:,:,None]*a[:,None,:]-P).reshape(N,-1)@B/sqrt(2)
    R=B.T@(np.kron(Pi,np.eye(L))+np.kron(np.eye(L),Pi))@B
    return r1,eigh(Z.T@Z/N,R+1e-9*np.eye(len(iu)),eigvals_only=True)[-1],np.round(np.diag(Pi),3)
def chain(x,L,n,f):  # q_{j+1} = coordinate chosen from past data
    N=len(x); cur=np.zeros(N,int); used=np.zeros((N,L),bool); out=np.zeros((N,n,L)); ix=np.arange(N)
    for j in range(n):
        out[ix,j,cur]=1; used[ix,cur]=1; z=x[ix,cur]
        cur=(cur+1+f(z))%L
        for _ in range(L): cur=np.where(used[ix,cur],(cur+1)%L,cur)
    return out
print('L6 pointer',lem6(6,3,lambda x:chain(x,6,3,lambda z:(abs(z)>1).astype(int)+2*(z>0))))
print('L6 stop-if-big',lem6(5,2,lambda x:chain(x,5,2,lambda z:np.where(abs(z)>1.5,0,2))))
def rot(x):
    L=x.shape[1];q1=np.zeros_like(x);q1[:,0]=1;z=x[:,0];q2=np.zeros_like(x);s=z>0
    q2[:,1]=np.where(s,1,1/sqrt(2));q2[:,2]=np.where(s,0,1/sqrt(2)); return np.stack([q1,q2],1)
print('L6 rotated',lem6(4,2,rot))
# Lemma 5: adaptive rule with jumps, random omega; Pi exact since the branch only depends on y1
L,n,d=8,2,1e-2; th=2*n/L; I=np.eye(L); W=[]
for k in range(30):
    r1=I[0]+(0 if k%3 else .5*rng.standard_normal(L)); r=[r1/np.linalg.norm(r1)]
    for v in (I[1]+.3*rng.standard_normal(L),I[2]+rng.standard_normal(L)): v=v-(v@r[0])*r[0]; r.append(v/np.linalg.norm(v))
    W.append((r,rng.uniform(.3,1.5)))
def half(Q,p=.5): a,V=np.linalg.eigh(Q); return (V*a**p)@V.T
def Pi(Q):
    S=half(Q); c=1+np.trace(Q)/L; out=0
    for r,tau in W:
        pr=2*(1-Phi(tau*c/sqrt(r[0]@Q@r[0])))
        for pb,r2 in ((pr,r[1]),(1-pr,r[2])):
            B=np.array([r[0],r2])@S; out=out+pb*B.T@np.linalg.solve(B@B.T,B)
    return out/len(W)
Q=I.copy()
for k in range(25000):
    Si=half(Q,-.5); G=Si@(th*I-Pi(Q))@Si; G/=1+np.linalg.norm(G)/5
    a,V=np.linalg.eigh(Q+.01*G); Qn=(V*np.clip(a,d,1))@V.T; r=np.linalg.norm(Qn-Q); Q=Qn
    if r<1e-11: break
P=Pi(Q); a,V=np.linalg.eigh(Q); E=V[:,a>d*1.0001]
print('L5 iter',k,'res',r,'comm',np.linalg.norm(P@Q-Q@P),'eigQ',np.round(a,3),'diag Pi',np.round(np.diag(V.T@P@V),3),'theta',th,'max on E',np.linalg.eigvalsh(E.T@P@E)[-1],'tr',np.trace(P))
# hidden spike, max norm, adaptive bisection: TV(any statistic) <= (s/2)sqrt(n/L)
L,n,N=4096,64,6000
def stat(x):
    N=len(x); best=[]
    S=x.reshape(N,32,128).sum(2); top=np.argsort(-abs(S),1)[:,:4]; m=np.zeros(N)
    for j in range(4):
        y=x.reshape(N,32,128)[np.arange(N),top[:,j]]
        while y.shape[1]>1:
            h=y.shape[1]//2; A=abs(y[:,:h].sum(1))>abs(y[:,h:].sum(1)); y=np.where(A[:,None],y[:,:h],y[:,h:])
        m=np.maximum(m,abs(y[:,0]))
    return m
for s in (2.83,8,20,40):
    x=rng.standard_normal((N,L)).astype('f4'); m0=stat(x); x[np.arange(N),rng.integers(0,L,N)]+=s; m1=stat(x)
    g=np.sort(np.r_[m0,m1]); ks=abs(np.searchsorted(np.sort(m0),g,'right')-np.searchsorted(np.sort(m1),g,'right')).max()/N
    print('spike s',s,'KS',ks,'TV bound',s/2*sqrt(n/L))
