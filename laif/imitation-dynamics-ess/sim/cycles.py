# Integration with LSODA and Radau, log coords y_i=log x_i/x_n,
# ESS checked exactly, periodic orbit by Newton on a section, Floquet multipliers.
import numpy as np, sys
from fractions import Fraction as F
from scipy.integrate import solve_ivp
def minors_neg(A):  # exact: symmetric part negative definite on sum z=0 (basis e_i-e_n)
    n=len(A);B=[[A[i][j]-A[n-1][j]-A[i][n-1]+A[n-1][n-1] for j in range(n-1)] for i in range(n-1)]
    S=[[-(B[i][j]+B[j][i])/F(2) for j in range(n-1)] for i in range(n-1)];piv=[]
    for k in range(n-1):
        piv.append(S[k][k])
        if S[k][k]<=0: return False,piv
        for i in range(k+1,n-1):
            h=S[i][k]/S[k][k];S[i]=[u-h*v for u,v in zip(S[i],S[k])]
    return True,piv
def setup(A,p,name):
    n=len(p);pay=[sum(A[i][j]*p[j] for j in range(n)) for i in range(n)];ok,piv=minors_neg(A)
    print('==',name,'sum p',sum(p),'equal payoffs',len(set(pay))==1,'neg def',ok,'pivots',[float(x) for x in piv],'diag',[str(A[i][i]) for i in range(n)])
    assert ok and len(set(pay))==1
    return np.array([[float(x) for x in r] for r in A]),np.array([float(x) for x in p])
def sysm(A,f,df):
    n=len(A)
    def X(y): e=np.exp(np.append(y,0)-max(y.max(),0));return e/e.sum()
    def rhs(t,y): a=f(A@X(y));return a[:-1]-a[-1]
    def jac(t,y):
        x=X(y);Dx=(np.diag(x)-np.outer(x,x))[:,:-1];G=df(A@x)[:,None]*(A@Dx);return G[:-1]-G[-1]
    return X,rhs,jac
def H(p,x): return float((p*np.log(p/x)).sum())
def study(A,p,f,df,starts,T,name):
    X,rhs,jac=sysm(A,f,df);last=None
    for s in starts:
        L=np.log(p)+s;y0=L[:-1]-L[-1];out=[]
        for m,tol in (('LSODA',1e-12),('Radau',1e-10)):
            if m=='Radau' and T>400: continue
            q=solve_ivp(rhs,(0,T),y0,method=m,jac=(lambda t,y:jac(t,y)),rtol=tol,atol=tol,t_eval=np.linspace(0,T,4001))
            h=np.array([H(p,X(v)) for v in q.y.T]);k=len(h)//10
            out.append((m,[ (round(float(h[i:i+k].min()),8),round(float(h[i:i+k].max()),8)) for i in (0,4*k,9*k)]));last=q.y[:,-1]
        print(name,'start',np.round(s,3),out)
    return last
def cycle(A,p,f,df,y0,name,Tmax=200,t0=.3):
    X,rhs,jac=sysm(A,f,df);n=len(y0)
    # section y[0]=const through y0
    ev=lambda t,y:y[0]-y0[0]
    ev.direction=np.sign(rhs(0,y0)[0]);
    def P(y):
        g=lambda t,Y:np.concatenate([rhs(t,Y[:n]),(jac(t,Y[:n])@Y[n:].reshape(n,n)).ravel()])
        e=lambda t,Y:Y[0]-y0[0]
        e.direction=ev.direction;e.terminal=True
        w=solve_ivp(g,(0,t0),np.concatenate([y,np.eye(n).ravel()]),method='DOP853',rtol=1e-12,atol=1e-13)
        q=solve_ivp(g,(t0,Tmax),w.y[:,-1],method='DOP853',rtol=1e-12,atol=1e-13,events=e)
        Y=q.y[:,-1];v=rhs(0,Y[:n]);M=Y[n:].reshape(n,n);D=M-np.outer(v,M[0])/v[0];return Y[:n],q.t[-1],D,M
    y=y0.copy()
    for it in range(12):
        z,T,D,M=P(y);r=(z-y)[1:];d=np.linalg.solve(np.eye(n-1)-D[1:,1:],r);y[1:]+=d
        if abs(r).max()<1e-12: break
    print(name,'period',T,'residual',abs(r).max(),'Floquet multipliers',np.linalg.eigvals(D[1:,1:]),'x',X(y));return y,T
if __name__=='__main__':
    r=[-1,10,20,-20,-10];A=[[F(r[(j-i)%5]) for j in range(5)] for i in range(5)];p=[F(1,5)]*5
    A5,p5=setup(A,p,'n=5 circulant');f=lambda u:np.exp(u/5);df=lambda u:np.exp(u/5)/5
    c=np.cos(2*np.pi*np.arange(5)/5)
    y=study(A5,p5,f,df,[1.5*c],300,'n5');cycle(A5,p5,f,df,y,'n5')
    e1,e2,e3=[24,24,-3,-3],[16,-16,7,-7],[7,-7,-2,2];p=[F(1,18)]*2+[F(4,9)]*2
    for nu,eps in ((F(1,20),F(1,100000)),(F(1,20),F(1,2000)),(F(1,5),F(1,500))):
        K=[[F(1,72)*(e1[i]*e2[j]-e2[i]*e1[j])-nu/9*e3[i]*e3[j]-eps*((1/p[i] if i==j else 0)-1) for j in range(4)] for i in range(4)]
        A=[[K[i][j]-K[j][j] for j in range(4)] for i in range(4)];A4,p4=setup(A,p,f'n=4 equal diagonal nu {nu} eps {eps}')
        v=np.array(e1)/12.;y=study(A4,p4,np.exp,np.exp,[.1*v,.2*v,.5*v] if eps<1e-4 else [.4*v],400,'n4')
        try: cycle(A4,p4,np.exp,np.exp,y,'n4',t0=1.)
        except Exception as x: print('no cycle',x)
