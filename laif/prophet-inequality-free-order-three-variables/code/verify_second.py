# second exact check of the order-only certificates, written separately from verify_order3.py and verify_upper_order3.py
# usage: python verify_second.py upper3_k1.json upper3_k2.json cert3_k1.json cert3_k2.json
import json,sys,itertools as it
from fractions import Fraction as F
from math import comb
from collections import defaultdict
def ren(w):
    r=[]; [r.append(a) for a in w if a not in r]; return r      # r[canonical]=actual
def upper(fn):
    C=json.load(open(fn)); k=C['k']; D=C['den']; ys=[F(i['y']) for i in C['instances']]; Y=sum(ys); assert all(y>=0 for y in ys)
    obj=defaultdict(lambda:[0,0,0])   # (canon word, order, p1, p2) -> weights of reward>t if accept 1st / 2nd / 3rd
    for I,y in zip(C['instances'],ys):
        lab,mass,cut=I['lab'],I['mass'],I['cut']; assert len(lab)==len(mass) and all(sum(m for l,m in zip(lab,mass) if l==a)==D and min(mass)>=0 for a in range(3))
        st={('',None):1}; scale=60     # states: letters a/b/c sample, A/B/C online; integer weights times 60 per block
        for b,(l,m) in enumerate(zip(lab,mass)):
            if b==cut: st={(s,len(s)):w for (s,_),w in st.items()}
            new=defaultdict(int)
            for (s,ct),w in st.items():
                rs=k-s.count('abc'[l]); ro='ABC'[l] not in s
                for j in range(rs+1):
                    ww=w*comb(rs,j)*m**j
                    new[(s+'abc'[l]*j,ct)]+=ww*scale
                    if ro:
                        assert scale%(j+1)==0
                        for q in range(j+1): new[(s+'abc'[l]*q+'ABC'[l]+'abc'[l]*(j-q),ct)]+=ww*m*(scale//(j+1))
            st={x:w for x,w in new.items() if w}
        den=scale**len(lab)*D**(3*k+3); full=[(s,ct if ct is not None else len(s),w) for (s,ct),w in st.items() if len(s)==3*k+3]
        assert sum(w for *_,w in full)==den
        nomax=F(1)
        for a in range(3): nomax*=1-F(sum(m for l,m in zip(lab[:cut],mass) if l==a),D)
        assert F(sum(w for s,ct,w in full if not any(c.isupper() for c in s[:ct])),den)==nomax
        agg=defaultdict(lambda:[0,0,0])
        for s,ct,w in full:
            word=[c for c in s if c.islower()]; r=ren(word); cw=''.join('abc'[r.index(c)] for c in word)
            pos=[s.index(c.upper()) for c in r]; rk=[sum(c.islower() for c in s[:p]) for p in pos]
            for o in it.permutations(range(3)):
                i,j,l=o; z=agg[(cw,o,rk[i],rk[j]+(pos[i]<pos[j]))]
                for q,x in enumerate(o):
                    if pos[x]<ct: z[q]+=w
        f=y/Y/(1-nomax)/den
        for key,z in agg.items():
            for q in range(3): obj[key][q]+=f*z[q]
    val=defaultdict(F)
    by=defaultdict(lambda:[F(0),F(0)])
    for (cw,o,p1,p2),z in obj.items(): b=by[(cw,o,p1)]; b[0]+=z[0]; b[1]+=max(z[1],z[2])
    for (cw,o,p1),b in by.items(): val[(cw,o)]+=max(b)
    tot=sum(max(v for (c,o),v in val.items() if c==cw) for cw in {c for c,_ in val}); cl=F(C['claim'])
    print(fn,'bound',float(tot),'claim',cl,'OK' if tot<=cl else 'FAIL',flush=True); return tot
def lower(fn):
    C=json.load(open(fn)); k,N,rho=C['k'],C['N'],F(C['rho']); LD=C['rule_den']; QD=C['Q_den']; assert N>=k+1
    rule={tuple(r['word']):r['orders'] for r in C['rule']}
    for w,os in rule.items():
        assert {tuple(o['order']) for o in os}==set(it.permutations(range(3))) and len(os)==6 and sum(o['lam'] for o in os)==LD
        for o in os:
            assert min(o['z1'])>=0 and all(0<=z and z+a<=o['lam'] for a,row in zip(o['z1'],o['z2']) for z in row) and len(o['z1'])==len(o['z2'])==3*k+1 and {len(r) for r in o['z2']}=={3*k+2}
    assert set(rule)=={w for w in set(it.permutations([0]*k+[1]*k+[2]*k)) if ren(w)==[0,1,2]}
    BL={}; mult=C['sizes']
    for b in C['blocks']:
        ty=tuple(b['type']); cut=b['cut']; Q=[[F(x,QD) for x in r] for r in b['Q']]; n=len(Q)
        assert all(Q[i][j]==Q[j][i] for i in range(n) for j in range(n))
        A=[r[:] for r in Q]                      # Gaussian elimination pivots >0
        for i in range(n):
            assert A[i][i]>0
            for r in range(i+1,n):
                q=A[r][i]/A[i][i]; A[r]=[a-q*c for a,c in zip(A[r],A[i])]
        fl=[tuple(x) for x in b['flags']]; assert len(set(fl))==n and (ty,cut) not in BL
        for (l,s,ab) in fl:
            assert ab in(0,1) and 0<=s<=len(ty) and N-ty.count(l)>=2       # two further letters available
            assert (ab==1 and s<=cut) or (ab==0 and s>=cut)
            if cut==0: assert ab==1               # then every form vanishes when nothing lies above t (row c=0)
        BL[(ty,cut)]=(b['Q'],{f:i for i,f in enumerate(fl)})
    worst=None; rows=0
    words=[w for w in set(it.permutations([0]*N+[1]*N+[2]*N))] if N<3 else None
    words=[]
    for A0 in it.combinations(range(1,3*N),N-1):
        S0=(0,)+A0; rest=[i for i in range(3*N) if i not in S0]
        for A1 in it.combinations(rest[1:],N-1):
            w=[2]*(3*N)
            for i in S0: w[i]=0
            for i in (rest[0],)+A1: w[i]=1
            words.append(w)
    for w in words:
        P=[[i for i in range(3*N) if w[i]==l] for l in range(3)]
        acc=defaultdict(int); mx=defaultdict(int); cnt=0
        for on in it.product(*P):
            for smp in it.product(*[it.combinations([i for i in P[l] if i!=on[l]],k) for l in range(3)]):
                cnt+=1; S=sorted(i for t in smp for i in t); r=ren([w[i] for i in S]); cw=tuple(r.index(w[i]) for i in S)
                above=[sum(1 for i in S if i<on[l]) for l in range(3)]; mx[min(on)]+=1
                for o in rule[cw]:
                    a,b,c=(r[x] for x in o['order']); z1=o['z1'][above[a]]; z2=o['z2'][above[a]][above[b]+int(on[a]<on[b])]
                    acc[on[a]]+=z1; acc[on[b]]+=z2; acc[on[c]]+=o['lam']-z1-z2
        assert sum(acc.values())==cnt*LD
        for c in range(1,3*N+1):
            sos=F(0)
            for sz in mult:
                pats=set(it.permutations(sz)); sets=[sorted(sum(x,())) for s in pats for x in it.product(*[it.combinations(P[l],s[l]) for l in range(3)])]
                for T in sets:
                    r=ren([w[i] for i in T]); ty=tuple(r.index(w[i]) for i in T); hit=BL.get((ty,sum(i<c for i in T)))
                    if not hit: continue
                    Q,ix=hit; free=[i for i in range(3*N) if i not in T]; left=[sum(w[i]==l for i in free) for l in range(3)]
                    fl={i:ix.get((r.index(w[i]),sum(t<i for t in T),int(i<c))) for i in free}
                    # E over fresh pair with labels (l1,l2): uniform over ordered pairs of distinct free letters with these labels
                    s=F(0)
                    for i in free:
                        if fl[i] is None: continue
                        for j in free:
                            if j!=i and fl[j] is not None: s+=F(Q[fl[i]][fl[j]],left[w[i]]*(left[w[j]]-(w[i]==w[j])))
                    sos+=s/QD/len(sets)
            sl=F(sum(v for p,v in acc.items() if p<c),cnt*LD)-rho*F(sum(v for p,v in mx.items() if p<c),cnt)-sos
            assert sl>=0,(w,c,float(sl)); rows+=1; worst=sl if worst is None else min(worst,sl)
    print(fn,'rho',rho,'rows',rows,'min slack',float(worst),'OK',flush=True)
for f in sys.argv[1:]: (upper if f.startswith('upper') else lower)(f)
