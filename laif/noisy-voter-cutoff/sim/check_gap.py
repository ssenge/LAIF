"""Monte Carlo test of Lemma 4: real noise in the irrelevant segments, weight 1/kappa, equals insertion of fresh colours."""
import itertools, math, numpy as np
from scipy.linalg import expm
import check_lib as c
rng=np.random.default_rng(5); q,th,sig=2,.5,1.5
A=c.graph(4,[(0,1),(1,2),(2,3),(0,2)]); P,X,L,pw=c.gen(A,q,th); n=4
nb=[np.nonzero(A[v])[0] for v in range(n)]
g=rng.random(16); nu=np.ones(16)/16@expm(sig*L); S=(1,2)
exact=0
for i,x in enumerate(X):
    for y in itertools.product((0,1),repeat=2):
        z=x.copy(); z[list(S)]=y; exact+=nu[i]/4*(1-2*y[0])*(1-2*y[1])*g[z@pw]
Ns=3000000; tot=np.zeros(Ns); W1=np.zeros(Ns)
for s in range(Ns):
    m=rng.poisson(n*sig); tm=np.sort(rng.random(m)*sig); v=rng.integers(n,size=m); no=rng.random(m)<th
    w=[int(nb[a][int(r*len(nb[a]))]) for a,r in zip(v,rng.random(m))]
    hit={a:None for a in S}; last={a:None for a in S}; ok=True
    for i in range(m-1,-1,-1):                       # backward exploration
        a=v[i]
        if a in hit and hit[a] is None:              # own event in the irrelevant segment
            if last[a] is None: last[a]=no[i]
        elif not no[i] and w[i] in hit and hit[w[i]] is None: hit[w[i]]=tm[i]
    W=1.
    for a in S:
        k=th*(1-math.exp(-(sig-hit[a]))) if hit[a] is not None else th*(1-math.exp(-sig))+math.exp(-sig)
        good=last[a] if last[a] is not None else hit[a] is None
        W*=bool(good)/k
    W1[s]=W
    if W:
        x=rng.integers(2,size=n)
        for i in range(m): x[v[i]]=rng.integers(2) if no[i] else x[w[i]]
        tot[s]=W*(1-2*x[1])*(1-2*x[2])*g[x@pw]
se=tot.std()/Ns**.5; print('insertion',round(exact,5),'weighted',round(tot.mean(),5),'+-',round(se,5),' E W',round(W1.mean(),4),'+-',round(W1.std()/Ns**.5,4))
assert abs(tot.mean()-exact)<4*se and abs(W1.mean()-1)<4*W1.std()/Ns**.5 and abs(exact)>10*se
