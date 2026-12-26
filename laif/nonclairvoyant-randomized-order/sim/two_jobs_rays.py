"""n=2, predicted order 1 then 2. Ray L: path e2=L e1, L in [0,inf]. extra over OPT:
wrong (a=1,b=r<=1, OPT=1+2r): r<=L: r/L ; r>L: 1-r+L.  right (a=1,b=s>=1, OPT=2+s): L<s: L ; L>=s: s-1+s/L."""
import numpy as np, sys
from scipy.optimize import linprog
N=int(sys.argv[1]) if len(sys.argv)>1 else 240
g=np.unique(np.r_[0,np.geomspace(1e-3,1,N)])
Ls=np.r_[g,1/g[g>0][::-1][1:],np.inf]
r=np.r_[1e-9,g[1:]]; s=np.r_[1/r[::-1]]
def wrong(L,r): return np.where(r<=L, r/np.maximum(L,1e-300), 1-r+np.where(np.isinf(L),0,L))/(1+2*r)
def right(L,s): return np.where(L<s, np.where(np.isinf(L),0,L), s-1+s/np.maximum(L,1e-300))/(2+s)
W=wrong(Ls[None],r[:,None]); C=right(Ls[None],s[:,None])
for eps in [.005,.01,.02,.05,.1,.15,.2,.25,.3]:
    m=len(Ls)
    A=np.vstack([np.c_[W,-np.ones(len(r))],np.c_[C,np.zeros(len(s))]])
    res=linprog(np.r_[np.zeros(m),1],A_ub=A,b_ub=np.r_[np.zeros(len(r)),eps*np.ones(len(s))],A_eq=np.r_[np.ones(m),0][None],b_eq=[1],method='highs')
    x=res.x[:-1]; y=-res.ineqlin.marginals
    b=2+9*eps; two=(b-np.sqrt(b*b-4))/2
    print('eps',eps,'delta',round(res.x[-1],6),'two-pt',round(max(two,0),6),'det',round(1/(1+6*eps),6))
    print('  prim',[(float('%.4g'%Ls[i]),round(x[i],4)) for i in np.where(x>1e-6)[0]])
    print('  dualW',[(float('%.4g'%r[i]),round(y[i],4)) for i in range(len(r)) if y[i]>1e-6])
    print('  dualC',[(float('%.4g'%s[i]),round(y[len(r)+i],4)) for i in range(len(s)) if y[len(r)+i]>1e-6])
