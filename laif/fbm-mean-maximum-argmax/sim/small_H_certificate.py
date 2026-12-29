"""COMPUTER-ASSISTED: E max B_H < 1/(H sqrt(2 pi)) on [H0,H1]. See PROOF.md, Theorem 7. Needs python-flint, about 25 s.
Exact integer pmfs; Gaussian integrals by Arb balls. Every step moves the law up in increasing convex order.
W = max_i(a Z_i + x W_i), i=1,2, x=2^-H rational, a rational with a^2 >= (1-x^2)/2."""
import sys
from fractions import Fraction as Q
from flint import arb, ctx
from math import isqrt
ctx.prec=400
S=1<<220; hinv=40                    # grid step 1/hinv, masses are integers with total S
A=lambda q: arb(q.numerator)/q.denominator
def fl(b): return int(b.lower().floor().unique_fmpz())
def ce(b): return int(b.upper().ceil().unique_fmpz())
def conv(p,q):                       # exact convolution of non-negative ints (Kronecker)
    B=60; m=(1<<(8*B))-1
    P=int.from_bytes(b''.join(t.to_bytes(B,'little') for t in p),'little')
    R=int.from_bytes(b''.join(t.to_bytes(B,'little') for t in q),'little')
    r=(P*R).to_bytes(B*(len(p)+len(q)),'little')
    return [int.from_bytes(r[i*B:(i+1)*B],'little') for i in range(len(p)+len(q)-1)]
def fix(p,tot):                      # rescale tot->S rounding down, missing mass to the top state (upward move)
    p=[t*S//tot for t in p]; p[-1]+=S-sum(p); return p
def gauss(a,K):                      # a Z on grid [-K,K]: mean-preserving splitting (hat masses); lost mass -> top K
    a_=A(a); s2=arb(2).sqrt(); sp=(2*arb.pi()).sqrt()
    C=lambda i:(lambda u: a_*(-(u/a_)**2/2).exp()/sp-u*(u/a_/s2).erfc()/2)(arb(i)/hinv)   # E(aZ-u)^+
    c=[C(i) for i in range(-K*hinv-1,K*hinv+2)]
    p=[max(0,fl((c[i-1]-2*c[i]+c[i+1])*hinv*S)) for i in range(1,len(c)-1)]
    p[-1]+=S-sum(p); assert p[-1]<S>>150; return p
def bound(x,K=8,steps=None):
    """rational upper bound for sup_m E W^(m)."""
    n,d=x.numerator,x.denominator
    a2=(1-x*x)/2; a=Q(isqrt(a2.numerator*10**24//a2.denominator)+1,10**12); assert a*a>=a2
    U=(arb(2).log()*A((1+x)/(1-x))).sqrt(); lo=-3*hinv
    hi=(ce(U)+13)*hinv
    # start law V0: P(V0>w)=min(1,exp(-(w-U)^2)) rounded up to the grid, cut at U+12
    F=[]; 
    for i in range(lo,hi+1):
        w=arb(i-1)/hinv-U            # P(rounded-up V0 >= i) = P(V0 > i-1)
        F.append(S if (w<=0 or not w>0) else min(S,ce((-w*w).exp()*S)))
    F.append(0); W=[F[k]-F[k+1] for k in range(len(F)-1)]; assert min(W)>=0 and sum(W)==S
    G=gauss(a,K); g0=-K*hinv
    if steps is None:
        steps=1; t=x
        while float(x)**steps>1e-5: steps+=1
    delta=arb(2)**-200                # E|V0-cut V0| <= e^{-144}/24 < 2^-200
    tail=(-(arb(K)/A(a))**2/2).exp()  # E(aZ-K)^+ <= a*exp(..)/sqrt(2pi) <= tail
    for _ in range(steps):
        xW=[0]*(len(W)+1)             # x*(i/hinv), split between floor and ceiling; common denominator d
        for k,t in enumerate(W):
            if t:
                q,r=divmod(n*(k+lo),d); xW[q-lo]+=t*(d-r); 
                if r: xW[q+1-lo]+=t*r
        assert xW[-1]==0
        s=conv(fix(xW[:-1],S*d),G)    # state index -> lo+g0+k
        L=[0]*len(W)
        for k,t in enumerate(s):
            j=k+g0                    # index relative to lo
            j=0 if j<0 else j         # raise to lo
            if j>=len(L):
                j=len(L)-1; lost.append((t,k)) 
            L[j]+=t
        c=0; M=[]
        for t in L: M.append((c+t)**2-c*c); c+=t
        W=fix(M,c*c)
        # mass above the top state was lowered to it: account for it in delta
        ov=sum(t*(k+g0-len(L)+1) for t,k in lost); lost.clear()
        delta=2*(tail+A(Q(ov,S*S*hinv))+A(x)*delta)
    return A(Q(sum(t*(k+lo) for k,t in enumerate(W)),S*hinv))+delta
lost=[]
if __name__=="__main__":
    B=lambda b,n=7:b.str(n)
    conj=lambda x: arb(2).log()/((-A(x).log())*(2*arb.pi()).sqrt())      # 1/(H sqrt(2pi)), H=-log2 x
    x=Q(9465,10000); H=-A(x).log()/arb(2).log(); print('start H',B(H)); assert H<arb('0.0794')
    end=Q(int(sys.argv[1]) if len(sys.argv)>1 else 9051,10000)
    while x>end:
        u=bound(x); y=x
        while y>end and u<conj(y-Q(1,10000)): y-=Q(1,10000)
        if y==x: print('stop at',x); break
        assert u<conj(y)
        print(f"x={x} H=[{B(H)}, {B(-A(y).log()/arb(2).log())}] bound {B(u)} < {B(conj(y))}",flush=True)
        x=y; H=-A(x).log()/arb(2).log()
    print('covered up to H =',B(H))
