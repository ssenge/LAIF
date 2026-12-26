# Corollary 4 (s<=1, closed form): b e^(r-1)<s and c e^(rho-1+tb)<=tb. Must imply cert and contain the thesis condition.
import numpy as np
from certify import cert
from criterion import thesis
rng=np.random.default_rng(2); n=C=T=0; k=0
while n<200000:
    r=rng.uniform(2,6); s=rng.uniform(.01,1); rho=rng.uniform(0,2); a=(r-rho)/s; c=rng.uniform(0,min(1,a*s/r)); b=c/a
    p=(r-a*s)/(1-c); q=(s-b*r)/(1-c)
    if s<=b*r or not(p<2 and q<2 and (2-p)*(2-q)>c*p*q): continue
    n+=1; tb=(2-s)*(2-rho)/(2-s+(r-2)/a); cor=b*np.exp(r-1)<s and c*np.exp(rho-1+tb)<=tb; th=thesis(r,s,a,b); C+=cor; T+=th
    assert cor or not th,(r,s,a,b)
    if cor and k<300: k+=1; assert cert(r,s,a,b),(r,s,a,b)
print('stable samples',n,'corollary %.3f thesis %.3f; corollary implied cert in %d cases'%(C/n,T/n,k))
