"""Local decrease of V in the SIR map with elasticity a = I*F'(I*)/F(I*), E=1-F, p=1-mk in [1-m,1]:
largest a with D - J^T D J >= 0, minimised over (m,p), against sqrt(2(1+E))-1 and sqrt(E)."""
import numpy as np
def ok(a,E,m,p):
    F=1-E; kap=m*F/p              # I*/S*
    J=np.array([[m*E,-m*F*a],[p,1-p*(1-a)]]); D=np.diag([1,kap])
    M=D-J.T@D@J; return np.linalg.eigvalsh(M/np.sqrt(np.outer(np.diag(D),np.diag(D)))).min()>=-1e-13
for E in (.02,.1,.3,.5,.7,.9,.98):
    best=(9,)
    for m in list(np.linspace(.01,.99,34))+[.999,.9999,.99999]:
        for fr in list(np.linspace(0,1,30))+[1e-3,1e-2]:
            p=1-m+fr*m
            lo,hi=0.,1.5
            for _ in range(26):
                a=(lo+hi)/2
                lo,hi=(a,hi) if ok(a,E,m,p) else (lo,a)
            best=min(best,(lo,m,p))
    print(E,"min a_max",best,"sqrt(2(1+E))-1 =",np.sqrt(2*(1+E))-1,"sqrt E",np.sqrt(E))
