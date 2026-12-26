"""Exact: EC <= max_mu (1/2) mu'R mu fails for one chain with 3 states."""
from fractions import Fraction as F
from sympy import Matrix, Rational as Q, ones
p=[Q(43,100),Q(43,100),Q(14,100)]; c={(0,1):Q(22,100),(0,2):Q(1),(1,2):Q(1)}
C=lambda i,j:c[min(i,j),max(i,j)]
pairs=[(0,1),(0,2),(1,2)]; A=Matrix.zeros(3); b=ones(3,1)
for k,(i,j) in enumerate(pairs):
    o=3-i-j
    A[k,k]=C(i,j)*(1/p[i]+1/p[j])+C(i,o)/p[i]+C(j,o)/p[j]
    A[k,pairs.index((min(o,j),max(o,j)))]-=C(i,o)/p[i]
    A[k,pairs.index((min(i,o),max(i,o)))]-=C(j,o)/p[j]
m=A.LUsolve(b); w=[C(i,j)*(1/p[i]+1/p[j]) for i,j in pairs]
# from 3 walks, jump along edge ij leaves the pair {j,o} (i jumps) or {i,o}
tot=sum(w); ec=1/tot
for i,j in pairs:
    o=3-i-j
    ec+=C(i,j)/p[i]/tot*m[pairs.index((min(o,j),max(o,j)))]+C(i,j)/p[j]/tot*m[pairs.index((min(o,i),max(o,i)))]
D=C(0,1)*C(0,2)+C(0,1)*C(1,2)+C(0,2)*C(1,2)
R=Matrix(3,3,lambda i,j:0 if i==j else (C(i,3-i-j)+C(j,3-i-j))/D)
s=R.LUsolve(ones(3,1)); print('mu*',(s/sum(s)).T); 
if min(s)>=0: r=1/(2*sum(s))
else: r=max(R[i,j]/4 for i,j in pairs)
# certificate that r is the max: mu* on the pair (0,1): R mu <= 2r everywhere
print('EC',ec,float(ec),'rho2',r,float(r),'ratio',float(ec/r),'sharp ratio',float(ec/(max(R)/3))); assert ec>r
import numpy as np; from lib import *
CC=np.array([[0,.22,1],[.22,0,1],[1,1,0]]); assert abs(EC(CC,np.array([.43,.43,.14]))-float(ec))<1e-12
assert abs(rho2(Rmat(CC))[0]-float(r))<1e-12
