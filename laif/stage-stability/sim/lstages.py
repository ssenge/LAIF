"""Rule of arXiv:2610.23557 carried over to the cycle with L stages: rate in row a = max(0, q - xi_a) + Delta, c = 1. Threshold r_K = 1 with the maximum over the imaginary axis,
and the largest |h| on the axis there. Monte Carlo with common random numbers."""
import numpy as np
rng=np.random.default_rng(0)
def D(xi,De,q):
    n,L=xi.shape; k=np.maximum(0,q-xi)+De; A=np.tile(-np.ones((L,L)),(n,1,1)); a=np.arange(L); A[:,a,a]-=k; A[:,a,(a-1)%L]+=k; return A
def stats(K,De,r,Z,oms):
    n,L=Z.shape; q=L; m=Z.mean(1,keepdims=True); xi=K*(np.sqrt(L*(1-r))*(Z-m)+np.sqrt(max(0,L*(1-r)+L**3*r))*m); A=D(xi,De,q); R=[];H=[]
    for om in oms:
        G=np.linalg.inv(1j*om*np.eye(L)-A); w=G.sum(1); g=(abs(G)**2).sum((1,2)).mean(); w2=(abs(w)**2).sum(1).mean(); f=1/(q*q+om*om)
        R.append(K*K*max(abs(np.linalg.eigvals(np.array([[(1-r)*g,(1-r)*L*f],[r*w2,r*L*L*f]]))))); H.append(abs((w*xi).sum(1).mean()/L))
    i=int(np.argmax(R)); return R[i],oms[i],max(H)
if __name__=='__main__':
    print('L rho Delta | K_c, omega of the maximum | largest |h| on the axis')
    oms=np.linspace(0,12,17)
    for L in (2,3,5,8):
        Z=rng.normal(size=(6000//L,L)); Z=np.r_[Z,-Z]
        for r in (0,-.8/(L*L-1),.4):
            for De in (.5,5):
                a,b=.2,12.
                for _ in range(11): m=(a+b)/2; a,b=(m,b) if stats(m,De,r,Z,oms)[0]<1 else (a,m)
                s=stats(a,De,r,Z,oms); print(L,'%.3f'%r,De,'| %.2f %.2f | %.2f'%(a,s[1],s[2]),flush=True); assert s[2]<1
