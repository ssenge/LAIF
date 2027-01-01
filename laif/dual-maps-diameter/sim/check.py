"""Exact checks for PROOF.md: (1) disc counts solve Tutte's recursion, (2) the formula for the killing rate kappa,
(3) the one-step laws, (4) size of g*sqrt(p/tau) and sqrt(p)*kappa/tau over many states."""
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
from math import comb, factorial as f, sqrt, prod, lgamma, exp, log

def sub(D):                                   # D = tuple d_1..d_k
    return product(*[range(d+1) for d in D])
def N(D): return sum((c+1)*d for c,d in enumerate(D))
def leaves(p,D): return N(D)+p-sum(D)
def Mult(p,D):
    return f(N(D)+p)//(f(leaves(p,D))*prod(map(f,D))) if leaves(p,D)>=0 else 0
def F(p,D):
    if p==0: return Fr(int(not any(D)))
    return Fr(p,N(D)+p)*Mult(p,D)
def w(D): return prod(comb(2*c+1,c+1)**d for c,d in enumerate(D))
def Zf(p,D): return comb(2*p,p)*w(D)*F(p,D)
def minus(D,E): return tuple(a-b for a,b in zip(D,E))
@lru_cache(None)
def W(p,D):                                   # Tutte's recursion = direct count of maps
    if p==0: return int(not any(D))
    s=0
    for c,d in enumerate(D):
        if d: s+=W(p+c,D[:c]+(d-1,)+D[c+1:])
    for j in range(p):
        for E in sub(D): 
            a=W(j,E)
            if a: s+=a*W(p-1-j,minus(D,E))
    return s
n=0
for D in product(range(3),range(3),range(3),range(2)):
    if N(D)>9: continue
    for p in range(0,4):
        V=leaves(p,D)+1
        if p==0 and any(D): continue
        assert W(p,D)*V==Zf(p,D),(p,D); n+=1
print("Tutte recursion = formula:",n,"cases")

def kappa_direct(p,D):
    M=N(D)+p; k=Fr(1)
    for c,d in enumerate(D):
        k-=Fr(d*4**c,comb(2*c+1,c+1)*M)
    for j in range(p):
        for E in sub(D):
            x=F(j,E)
            if x: k-=Fr(2*comb(2*j,j),4**(j+1))*x*Mult(p-1-j,minus(D,E))/((leaves(j,E)+1)*Mult(p,D))
    return k
def I(a,p):                                   # int s^a * sum_{j>=p} C(2j,j)(s/4)^j ds = int s^a(1-s)^(-1/2) - finite sum
    c=a+1; return Fr(2*4**(c-1),comb(2*c-1,c)*c)-sum(Fr(comb(2*j,j),4**j*(a+j+1)) for j in range(p))
def kappa_formula(p,D):
    M=N(D)+p
    return (I(0,p)-sum(Fr((c+1)*d,M)*I(c,p) for c,d in enumerate(D)))/2
n=0
for D in product(range(3),range(3),range(3),range(2),range(2)):
    for p in range(1,5):
        assert kappa_direct(p,D)==kappa_formula(p,D)>=0,(p,D); n+=1
        # pointed one-step law sums to one
        t=sum(Zf(p+c,D[:c]+(d-1,)+D[c+1:]) for c,d in enumerate(D) if d)
        t+=sum(2*Zf(j,E)/(leaves(j,E)+1)*Zf(p-1-j,minus(D,E)) for j in range(p) for E in sub(D) if F(j,E))
        assert t==Zf(p,D); n+=1
print("kappa identity and total mass:",n,"cases")

# (4) large states with one or two degrees; forest law of the swallowed part computed through the ballot formula
import numpy as np
def b(j): return exp(lgamma(2*j+1)-2*lgamma(j+1)-2*j*log(2))
def lc(n,k): return lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)
def stats(p,D):                               # D dict c->d, c>=2
    Nn=sum(c*d for c,d in D.items()); M=Nn+p; L=M-sum(D.values())
    tau=p/M+sum(c*d/M*min(1,c/p) for c,d in D.items())
    r=lambda q:q*b(q)
    psi=lambda c:exp((c-1)*log(4)-lc(2*c-1,c))
    g=sum(d/(M-1)*r(p+c-1)/r(p)*psi(c)*min(1,c/p) for c,d in D.items())
    items=list(D.items()); lM=lgamma(M)-lgamma(L)-sum(lgamma(d+1) for _,d in items)
    for j in range(p):
        beta=b(j)*b(p-1-j)/b(p)/4
        if j==0: e=1.
        elif j==p-1: e=1/L
        else:
            e=0.
            for E in product(*[range(d+1) for _,d in items]):
                s=j+sum(c*a for (c,_),a in zip(items,E)); z=s-sum(E); R=M-1-s
                if R<=0: continue
                lp=lgamma(s+1)-lgamma(z+1)-sum(lgamma(a+1) for a in E)+lgamma(R+1)-lgamma(L-1-z+1)-sum(lgamma(d-a+1) for (_,d),a in zip(items,E))-lM
                e+=exp(lp)*(j/s)*((p-1-j)/R)/((p-1)/(M-1))/(z+1)
        g+=2*beta*(p-1)/p*L/(M-1)*e*min(1,(j+2)/p)
    s=(np.arange(200000)+.5)/200000; u=1-s*s            # s = 1-u^2 substitution; (1-s)^(-1/2) ds = 2 du
    v=u.copy(); fin=np.zeros_like(u); pw=np.ones_like(u)
    for j in range(p): fin+=b(j)*pw; pw*=v
    dens=(1/s-fin)*2*s
    br=1-sum(c*d/M*v**(c-1) for c,d in D.items())
    k=.5*np.mean(dens*br)
    return g*sqrt(p/tau),k*sqrt(p)/tau,g/k/M**.25
if __name__=="__main__":
    st=[(p,{2:m}) for p in (2,5,20,60) for m in (10,200,1500)]
    st+=[(p,{2:150,A:k}) for p in (2,6,20,60) for A in (10,40,200) for k in (1,3)]
    st+=[(p,{A:k}) for p in (2,10,50) for A in (30,300) for k in (1,10,30)]
    R=np.array([stats(*x) for x in st])
    print("states",len(st)," max g*sqrt(p/tau) %.3f  min kappa*sqrt(p)/tau %.3f  max g/(kappa M^.25) %.3f"%(R[:,0].max(),R[:,1].min(),R[:,2].max()))
