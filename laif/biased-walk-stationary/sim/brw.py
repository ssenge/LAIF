# max stationary prob of v under eps-biased walk (average-reward MDP, policy iteration) vs p^(1-eps)
import numpy as np
def best(W,v,eps):
    n=len(W);d=W.sum(1);P=W/d[:,None];B=P.argmax(1)
    for _ in range(200):
        Q=(1-eps)*P.copy();Q[np.arange(n),B]+=eps
        # solve lam+h=r+Qh, h[v]=0
        A=np.eye(n)-Q;A[:,v]=1;r=np.zeros(n);r[v]=1
        x=np.linalg.solve(A,r);lam=x[v];h=x.copy();h[v]=0
        H=np.where(W>0,h[None,:],-np.inf);N=H.argmax(1)
        keep=H[np.arange(n),B]>=H[np.arange(n),N]-1e-12*(1+abs(h).max());N[keep]=B[keep]
        if (N==B).all():break
        B=N
    return lam,d[v]/d.sum()
def chk():
    W=np.zeros((9,9));W[0,1:]=1;W[1:,0]=1
    l,p=best(W,0,.3);assert abs(l-.5)<1e-9 and abs(p-.5)<1e-9
    l,p=best(np.ones((2,2))-np.eye(2),0,.3);assert abs(l-.5)<1e-9

if __name__ == '__main__':
    chk()
    print('ok')
