"""Mortality of a class that goes on to exert pressure (example in Theorem E): exact linear growth and runs from small perturbations.
Both species breed once at age 10 (q=b*=1). Predators aged 7 kill prey aged 2; prey survivors are eaten at age 10."""
import numpy as np
from scipy.special import lambertw
for xy in (.45,.49,.51,.55,.7):
    x=np.sqrt(xy); A=np.zeros((30,30)); A[2:,:-2]=np.eye(28); lag=lambda k,j:2*(k-1)+j
    A[0,lag(10,0)]+=.5; A[0,lag(15,1)]-=x/2; A[1,lag(10,1)]+=.5; A[1,lag(10,0)]+=x/2; A[1,lag(15,1)]-=xy/2
    R=max(abs(np.linalg.eigvals(A)))
    b=1+1e-6*np.random.default_rng(0).normal(size=(4030,2)); mn=9.
    for t in range(30,4030):
        D=x*(b[t-15,1]-1); b[t]=lambertw([b[t-10,0]*np.exp(1-D),b[t-10,1]*np.exp(1+x*(b[t-10,0]*np.exp(-D)-1))]).real
    print("product of the two links %.2f (limit of Theorem E: .5): spectral radius %.6f, |b-1| at the end %.1e, smallest value %.1e"%(xy,R,abs(b[-30:]-1).max(),b.min()))
    assert (R>1)==(xy>.5)
