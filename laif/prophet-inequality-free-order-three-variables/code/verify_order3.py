"""Exact check of an order-only certificate for n=3 (standard library, integers and fractions only).
Checks (a) the rule is feasible, (b) every Q is positive definite, (c) for every word u with N letters of each of the labels 0,1,2
(top to bottom) and every cut c>=1:  avg[ Pr(reward>t) - rho*1{max>t} ] - (average of the quadratic forms) >= 0,
(d) blocks with cut 0 (all type letters below t) use only flags above t, so for c=0 both sides vanish."""
import json,sys
from fractions import Fraction as F
from itertools import combinations,permutations,product
C=json.load(open(sys.argv[1])); k,N,rho=C['k'],C['N'],F(C['rho']); D,E=C['rule_den'],C['Q_den']
rule={}
for r in C['rule']:
    assert sum(o['lam'] for o in r['orders'])==D and sorted(map(tuple,(o['order'] for o in r['orders'])))==sorted(permutations(range(3)))
    for o in r['orders']:
        assert o['lam']>=0 and len(o['z1'])==3*k+1 and all(len(z)==3*k+2 for z in o['z2'])
        for a,row in zip(o['z1'],o['z2']): assert a>=0 and all(z>=0 and a+z<=o['lam'] for z in row)
    rule[tuple(r['word'])]=r['orders']
def canon(w):
    ren={}
    for a in w: ren.setdefault(a,len(ren))
    for a in range(3): ren.setdefault(a,len(ren))
    return tuple(ren[a] for a in w),ren
blocks={}
for b in C['blocks']:
    Q=b['Q']; n=len(Q); assert all(Q[i][j]==Q[j][i] for i in range(n) for j in range(n)); assert len({tuple(f) for f in b['flags']})==n==len(b['flags'])
    assert b['cut']>0 or all(f[2]==1 for f in b['flags']),('cut 0 with a flag below t',b['type'])   # so the form vanishes in the row c=0
    A=[r[:] for r in Q]; prev=1                                  # Bareiss: leading minors, all must be positive
    for i in range(n):
        assert A[i][i]>0,('not positive definite',b['type'],b['cut'])
        for r in range(i+1,n):
            for s in range(i+1,n): A[r][s]=(A[r][s]*A[i][i]-A[r][i]*A[i][s])//prev
        prev=A[i][i]
    blocks[(tuple(b['type']),b['cut'])]=(Q,{tuple(f):i for i,f in enumerate(b['flags'])})
def words():
    def rec(w,c,seen):
        if len(w)==3*N: yield tuple(w); return
        for l in range(min(seen+1,3)):
            if c[l]<N: yield from rec(w+[l],[c[m]+(m==l) for m in range(3)],max(seen,l+1))
    yield from rec([],[0]*3,0)
rows=0;mins=None
assert set(rule)=={canon(w)[0] for w in set(permutations([0]*k+[1]*k+[2]*k))} if k<3 else True
for u in words():
    pos=[[i for i in range(3*N) if u[i]==l] for l in range(3)]; R=[0]*(3*N+1); M=[0]*(3*N+1); cnt=0
    ch=[[(o,s) for o in pos[l] for s in combinations([i for i in pos[l] if i!=o],k)] for l in range(3)]
    for tr in product(*ch):
        cnt+=1; on=[a[0] for a in tr]; S=sorted(sum((a[1] for a in tr),())); w,ren=canon([u[i] for i in S]); back={b:a for a,b in ren.items()}
        rk=[sum(s<on[l] for s in S) for l in range(3)]; M[min(on)]+=1
        for o in rule[w]:
            i,j,l=(back[a] for a in o['order']); a=o['z1'][rk[i]]; b=o['z2'][rk[i]][rk[j]+(on[i]<on[j])]
            R[on[i]]+=a; R[on[j]]+=b; R[on[l]]+=o['lam']-a-b
    sos=[F(0)]*(3*N+1)
    for sz in C['sizes']:
        sets=[sum(x,()) for s in set(permutations(sz)) for x in product(*[combinations(pos[l],s[l]) for l in range(3)])]; acc={}
        for T in sets:
            T=sorted(T); ty,ren=canon([u[i] for i in T]); left={l:N-sum(u[i]==l for i in T) for l in range(3)}
            rest=[i for i in range(3*N) if i not in T and left[u[i]]>=2]; pr=[sum(q<i for q in T) for i in rest]
            for c in range(1,3*N+1):
                bk=blocks.get((ty,sum(q<c for q in T)))
                if not bk: continue
                Q,ix=bk; ids=[ix.get((ren[u[i]],p,1 if i<c else 0)) for i,p in zip(rest,pr)]
                for x,i in enumerate(rest):
                    if ids[x] is None: continue
                    for y,j in enumerate(rest):
                        if x!=y and ids[y] is not None:
                            den=left[u[i]]*(left[u[j]]-(u[i]==u[j])); acc[(c,den)]=acc.get((c,den),0)+Q[ids[x]][ids[y]]
        for (c,den),q in acc.items(): sos[c]+=F(q,den*E*len(sets))
    cr=cm=0
    for c in range(1,3*N+1):
        cr+=R[c-1]; cm+=M[c-1]; s=F(cr,cnt*D)-rho*F(cm,cnt)-sos[c]; assert s>=0,(u,c,float(s)); rows+=1; mins=s if mins is None or s<mins else mins
print(sys.argv[1],'VERIFIED: k =',k,'N =',N,'ratio >=',rho,'=',float(rho),'rows',rows,'blocks',len(blocks),'smallest slack',float(mins))
