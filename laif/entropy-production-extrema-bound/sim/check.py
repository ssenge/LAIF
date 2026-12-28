"""Checks for PROOF.md; not part of any proof. Needs numpy.
Part 1: two-mode law of Theorem 3, U_ext and the gap (floating point).
Part 2: the jump tree of Section 4 (exact fractions).
Part 3: the first-exit formula for P_a in Theorem 1 on a randomly stopped lattice walk (exact fractions)."""
from fractions import Fraction as F
import numpy as np, random
rho=lambda l,h:np.log(h/l)/(h-l)
# part 1: classes as (l,h,prob), fine midpoint grid in the hitting-probability variable
C=[]
N=200000; u=(np.arange(N)+.5)/N
for a,b in((.5,1.5),(.25,5.)):
    p=(b-1)/(b-a)                      # exits at a: P(H>=h)=(1-a)/(h-a)
    lo=(1-a)/(b-a); s=lo+(1-lo)*u; C.append((np.full(N,a),a+(1-a)/s,np.full(N,.5*p/N)))
    lo=(b-1)/(b-a); s=lo+(1-lo)*u; C.append((b-(b-1)/s,np.full(N,b),np.full(N,.5*(1-p)/N)))
l,h,w=map(np.concatenate,zip(*C))
K=(w*h).sum()-1; o=np.argsort(-rho(l,h)); d=(w*(h-l))[o]; c=np.cumsum(d); r=np.clip((K-(c-d))/d,0,1)
U=-(w*np.log(h)).sum()+(r*(w*np.log(h/l))[o]).sum()
S=.25*np.log(4/3)+.5*(16/19*np.log(4)-3/19*np.log(5))
print("two-mode: mass",w.sum(),"U_ext",U,"max over martingales S",S,"gap",U-S,"lambda",rho(l,h)[o][np.searchsorted(c,K)])
g=3/8*np.log(19/15)*(2*np.log(1.5)-np.log(16)/3.75); print("hand lower bound of gap",g); assert U-S>g>0
# part 2
P={(F(1,4),1,F(1,4)):F(1,3),(F(1,2),1,F(1,2)):F(1,3),(1,2,1):F(1,36),(1,2,2):F(7,36),(1,3,3):F(1,36)+F(1,12)}
assert sum(P.values())==1 and sum(m*p for (_,_,m),p in P.items())==1
assert F(1,3)*F(1,4)+F(1,3)*F(1,2)+F(1,4)*2+F(1,12)*3==1 and F(1,9)*1+F(7,9)*2+F(1,9)*3==2
print("tree mean EP",-sum(float(p)*np.log(float(m)) for (_,_,m),p in P.items()),"U_ext in [1]: 0.436301")
# part 3: walk from 0 on integers, stop w.p. s(I,S) at each range extension; Pa from the law of (I,S,X) vs direct count
random.seed(1); R=7; k={}
key=lambda i,s,x:k.setdefault((i,s,x),F(random.randint(0,3),4))
law={}; hit={}; st={(0,0,0):F(1)}
for n in range(R):                         # range n; states at an endpoint
    new={}
    for (i,s,x),p in st.items():
        hit[(i,s,x)]=p; q=key(i,s,x); law[(i,s,x)]=law.get((i,s,x),0)+p*q; p*=1-q
        up=F(x-(i-1),(s+1)-(i-1))
        for t,pr in(((i,s+1,s+1),up),((i-1,s,i-1),1-up)): new[t]=new.get(t,0)+p*pr
    st=new
for (i,s,x),p in st.items(): law[(i,s,x)]=p; hit[(i,s,x)]=p
for A in range(1,R):
    for B in range(1,R-A+1):               # box -A<..<B
        f=(B-sum((B-x)*p for (i,s,x),p in law.items() if i>-A and s<B))/F(A+B)
        g=sum(p for (i,s,x),p in hit.items() if i==-A and x==-A and s<B)
        assert f==g
print("first-exit formula verified exactly on a random rule")
