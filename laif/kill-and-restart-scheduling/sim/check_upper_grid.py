# second, independent check of the certificate: dense floating-point grid on the original conditions (not the polynomial forms)
import json,os,numpy as np
d=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'upper_cert.json')))
L=float(d['L']);c=float(d['c']);C=L*(c-1)/2
k=np.polynomial.Polynomial([float(v) for v in d['k']]);pi=np.polynomial.Polynomial([float(v) for v in d['pi']])
K=k.integ();w=k+k.deriv();D=np.linspace(1e-4,L,3000)
print('C1',k.deriv()(D).max(),'C2',w.deriv()(D).max(),'C3',pi.deriv()(D).max())
print('C4',(2*pi(D)+D*pi.deriv()(D)-2+2*C*np.exp(-D)-L/D*K(D)-L*k(D)).min())
t=np.linspace(0,.9999,2000)[:,None];x=t*D;W=w.integ()
print('C5',((L-x)*(k(0)-k(D)+W(x)-W(0)+(L-x)*(W(D)-W(x))/(D-x)-pi(D))-(L-D)*pi.deriv()(D)).min())
# direct test of (T'),(F') with random step histories h
rng=np.random.default_rng(1);wt=wf=9e9
for _ in range(20000):
    D0=rng.uniform(.01,1)*L;q=rng.integers(1,6);cut=np.sort(np.r_[0,rng.uniform(0,D0,q-1),D0]);v=np.sort(rng.exponential(1,q)**3);wd=np.diff(cut)
    v=1+v*(L-D0)/np.dot(v,wd);nu=1/v[-1]
    Ik=np.dot(v,np.diff(K(cut)));Iw=np.dot(v,np.diff(W(cut)));p,dp=pi(D0),pi.deriv()(D0)
    wt=min(wt,k(0)-k(D0)+Iw-p-(1-nu)*dp);wf=min(wf,-(2-2*C*np.exp(-D0)-2*p-L*nu*dp+Ik+L*k(D0)))
print('T slack',wt,'F slack',wf);assert min(wt,wf)>=0
