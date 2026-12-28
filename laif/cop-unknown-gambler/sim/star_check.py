# Exact / interval check of the two star certificates (limit N -> infinity).
# lower: Lemma 5, integers rounded down.   upper: Theorem 4 with la = 1, plan given by transition probabilities, interval arithmetic over all p in (0,1].
import json,sys
from fractions import Fraction as Fr
from mpmath import iv,mp,mpf
iv.dps=25; mp.dps=40; S=10**24
def fl(x): return (x.numerator*S)//x.denominator
def ivlow(x): return fl(Fr(int(mp.floor(mpf((x*S).a))),S))      # integer lower bound of S*x
def lower(c):
    h=[Fr(x) for x in c['h']]; M=len(h); KS=c['KS']; nmax=c['nmax']; la=[Fr(x) for x in c['lam']]; P=[Fr(x) for x in c['P']]
    yK=[[Fr(x) for x in r] for r in c['yK']]; E=[Fr(x) for x in c['E']]                       # E = decimal value used for e^{-y_oo}; then y_oo = -ln E
    assert sum(la)==1 and min(la)>=0 and P[-1]==0 and all(P[j]>=P[j+1] for j in range(M)) and len(P)==M+1 and all(0<=x<=1 for r in yK for x in r) and all(0<x<=1 for x in E)
    A=Fr(0)
    for j in range(M-1,-1,-1): A+=h[j]*E[j]; assert P[j]>=la[-1]*A,('condition A',j)
    # (A) on slot interiors: P and la*int are both linear on each slot, so the nodes suffice
    pw=[[Fr(K-1,K)**n for n in range(nmax+1)] for K in KS]
    p=[fl(x) for x in P]; W=[0]*(nmax+1)
    for j in range(M-1,-1,-1):
        co=[la[i]*K*yK[i][j]**(K-1)*h[j] for i,K in enumerate(KS)]; e=la[-1]*E[j]*h[j]
        w=[fl((sum(co[i]*pw[i][n] for i in range(len(KS))) if n<nmax else Fr(0))-e*n)+W[n] for n in range(nmax+1)]
        V=w[:]; inside=10**60                       # inside(n) = best continuation when on the leaf with n steps done
        for n in range(nmax,-1,-1):
            if n<nmax: V[n]=min(w[n],p[j]+p[j]+inside)      # centre step + first step, then inside(n+1)
            inside=min(w[n],p[j]+inside)
        W=V
    I=sum(h[j]*(P[j]+P[j+1])/2 for j in range(M)); I+=sum(h[j]*la[i]*(K-1)*yK[i][j]**K for j in range(M) for i,K in enumerate(KS))
    g=sum((iv.mpf(h[j].numerator)/h[j].denominator)*(iv.mpf(E[j].numerator)/E[j].denominator)*(1-iv.log(iv.mpf(E[j].numerator)/E[j].denominator)) for j in range(M))
    return Fr(W[0],S)-I+la[-1]*Fr(ivlow(g),S)
def upper(c,slack):
    ns=c['ns']; assert ns[0]==0 and all(0<=Fr(x)<=1 for t in (c['enter'],c['cont']) for r in t for x in r)
    A=len(ns); X=lambda x:iv.mpf(x); pi=[iv.mpf(int(a==0)) for a in range(A)]; PI=[pi]; T=[]
    for en,co in zip(c['enter'],c['cont']):          # en[a]: probability to visit from state a; co[a]: probability to go on from ns[a] to ns[a+1] while there
        ins=iv.mpf(0); new=[]; t=iv.mpf(0)
        for a in range(A):
            e=pi[a]*X(en[a]); fresh=e; stay=pi[a]-e
            go_new=fresh                              # a leaf just entered always makes a step
            go_old=ins*X(co[a]); leave=ins-go_old
            if a==A-1: assert en[a]=='0' and co[a]=='0'
            new.append(stay+leave); t+=e+((go_new+go_old)*(ns[a+1]-ns[a]) if a<A-1 else 0); ins=go_new+go_old
        pi=new; PI.append(pi); T.append(t)
    J=len(T); inner=sum(T[j]*(iv.exp(-iv.mpf(j))+iv.exp(-iv.mpf(j+1)))/2 for j in range(J))+iv.exp(-iv.mpf(J))*3*(1+iv.exp(iv.mpf(-2)))/(2*(1-iv.exp(iv.mpf(-2))))
    m1=[sum(q[a]*ns[a] for a in range(A)) for q in PI]; m2=[sum(q[a]*ns[a]*(ns[a]-1) for a in range(A)) for q in PI]
    def sup(p1,p2):
        P2=iv.mpf(p2); pw=[iv.mpf(1)]
        if p1>0: pw=[(1-iv.mpf(p1))**n for n in ns]
        s=[]
        for j in range(J+1):
            best=(-m1[j]+m2[j]*P2/2).b
            if p1>0: best=min(best,(iv.log(sum(PI[j][a]*pw[a] for a in range(A)))/P2).b)
            s.append(iv.mpf(iv.exp(iv.mpf(min(best,mpf(0)))).b))
        best=(-2+P2).b
        if p1>0: best=min(best,(2*iv.log(1-iv.mpf(p1))/P2).b)
        r=iv.mpf(iv.exp(iv.mpf(min(best,mpf(0)))).b)
        if r.b>=1: return mpf('inf')
        return (sum(T[j]*(s[j]+s[j+1])/2 for j in range(J))+s[J]*3*(1+r)/(2*(1-r))).b
    target=mpf(c['upper'])+mpf(slack); worst=inner.b; st=[(mpf(i)/64,mpf(i+1)/64) for i in range(64)]; cells=0
    while st:
        a,b=st.pop(); cells+=1; v=sup(a,b)
        if v<=target: worst=max(worst,v)
        else:
            assert b-a>mpf(2)**-40,('fails near',a,v); m=(a+b)/2; st+=[(a,m),(m,b)]
    return worst,cells
if __name__=='__main__':
    for f in sys.argv[1:]:
        c=json.load(open(f)); v=lower(c); print(f,'star lower bound certified >=',(v.numerator*10**6)//v.denominator/10**6,flush=True)
        w,k=upper(c,0.0006); print(f,'star upper bound certified <=',float(w)+1e-9,'cells',k,flush=True)
