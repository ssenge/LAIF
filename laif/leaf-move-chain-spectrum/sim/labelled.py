"""Full labelled chain, exact modulo primes, no isotypic reduction. usage: labelled.py n (8 or 9), after iso.py 4, ..., iso.py n-1 in the same folder
prod over predicted eigenvalues of (M - e) kills one tree of every shape (so, by S_n, everything); multiplicities from the moments trace M^k by Vandermonde."""
import sys,time,ast,json
from compare import *
n=int(sys.argv[1]); t=time.time(); mu=(1,)*n; S=states(mu); N=len(S)
low={}; I=np.empty((n,N),np.int64)
for T,i in S.items():
    for c in range(n):
        (T1,)=Del(T,c); I[c,i]=low.setdefault((c,T1),len(low))
L=len(low); assert (np.bincount(I.ravel(),minlength=L)==2*n-5).all()   # blocks of size 2n-5
print("n",n,"trees",N,"blocks",L,"built",round(time.time()-t,1),flush=True)
def mul(v,p):
    d=np.zeros(L,np.int64)
    for c in range(n): np.add.at(d,I[c],v)
    d%=p; r=np.zeros(N,np.int64)
    for c in range(n): r+=d[I[c]]
    return r%p
# prediction from Theorem 2 with k_nu from compare.py's method up to level n-1
k={v:json.load(open(f"iso{m}.json")).get(str(v),{}).get(str(float(m*(2*m-5))),0) for m in range(4,n) for v in parts(m)}
pred=Counter({n*(2*n-5):1})
for l in parts(n):
    for v,kv in k.items():
        if kv and strip(l,v): s=sum(v); pred[n*(n-4)-s*(s-4)+2*(cont(l)-cont(v))]+=kv*nd(l)
pred[0]=N-sum(pred.values()); ev=sorted(pred); print("distinct eigenvalues predicted",len(ev),"kernel",pred[0])
shape={}; orb=Counter()
one=lambda t: 0 if not kids[t] else pair(one(kids[t][0]),one(kids[t][1]))
for T,i in S.items(): s=canon([one(b) for b in T]); shape.setdefault(s,i); orb[s]+=1
print("shapes",len(shape),sorted(orb.values()))
for p in (2147483629,2147483587):
    tr=[0]*len(ev)
    for s,i in shape.items():
        v=np.zeros(N,np.int64); v[i]=1; w=v.copy()
        for a in range(len(ev)): tr[a]=(tr[a]+orb[s]*int(v[i]))%p; v=mul(v,p)
        for e in ev: w=(mul(w,p)-e*w)%p
        assert not w.any()
    # multiplicities: m_j = sum_k c_jk tr_k with Lagrange polynomials
    for j,e in enumerate(ev):
        q=[1]; den=1
        for f in ev:
            if f!=e: q=[((q[a-1] if a else 0)-f*(q[a] if a<len(q) else 0))%p for a in range(len(q)+1)]; den=den*(e-f)%p
        m=sum(x*y for x,y in zip(q,tr))*pow(den,-1,p)%p
        assert m==pred[e],(e,m,pred[e])
    print("prime",p,"minimal polynomial and all",len(ev),"multiplicities agree",round(time.time()-t,1),flush=True)
print("smallest gaps",[(n*(2*n-5)-e,pred[e]) for e in ev[::-1][:6]])
