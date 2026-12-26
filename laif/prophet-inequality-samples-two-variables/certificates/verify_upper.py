"""Exact check of certificate_FO_k*.json (standard library only).
For each word u with N letters of each label, listed top to bottom, and each cut c (c letters above t):
   R(u,c) - rho*M(u,c) = S(u,c) + slack,   slack >= 0,
R = average reward indicator, M = average indicator that the online maximum exceeds t,
S = average of the quadratic forms of the certificate (each block and its image under exchange of labels)."""
import json, sys
from fractions import Fraction as F
from itertools import combinations
def main(fn):
    C=json.load(open(fn)); k,N,rho=C['k'],C['N'],F(C['rho'])
    rule={w:[F(a) for a in v] for w,v in C['rule'].items()}
    sw=lambda w:''.join('10'[int(a)] for a in w)
    words=[''.join('1' if i in s else '0' for i in range(2*k)) for s in combinations(range(2*k),k)]
    assert set(words)==set(rule)
    for w in words:
        lam=rule[w][0]; assert 0<=lam<=1 and lam+rule[sw(w)][0]==1 and all(0<=z<=lam for z in rule[w][1:])
    # joint probability "open label l and accept x at position j"
    def Z(w,l,j):
        v=rule[w if l==0 else sw(w)][1:]; return v[j] if j<len(v) else F(0)
    lamf=lambda w,l: rule[w][0] if l==0 else 1-rule[w][0]
    blocks={}
    for b in C['blocks']:
        B=[[F(a) for a in r] for r in b['basis']]; Y=[[F(a) for a in r] for r in b['Y']]; q=len(Y); n=len(b['flags'])
        assert all(Y[i][j]==Y[j][i] for i in range(q) for j in range(q))
        A=[r[:] for r in Y]                       # Gaussian elimination: all pivots positive => positive definite
        for i in range(q):
            assert A[i][i]>0
            for r in range(i+1,q):
                f=A[r][i]/A[i][i]
                for s in range(i,q): A[r][s]-=f*A[i][s]
        Q=[[sum(B[a][i]*Y[a][c]*B[c][j] for a in range(q) for c in range(q)) for j in range(n)] for i in range(n)]
        fl={tuple(f):i for i,f in enumerate(b['flags'])}
        blocks.setdefault((b['type'],b['cut']),[]).append((Q,fl,0)); 
        blocks.setdefault((sw(b['type']),b['cut']),[]).append((Q,fl,1))
    mins=None; zero=0; rows=0
    for sset in combinations(range(2*N),N):
        u=''.join('1' if i in sset else '0' for i in range(2*N))
        P=[[i for i in range(2*N) if u[i]==str(l)] for l in (0,1)]
        diff=[F(0)]*(2*N+1); cnt=0
        for x in P[0]:
            for y in P[1]:
                for S0 in combinations([i for i in P[0] if i!=x],k):
                    for S1 in combinations([i for i in P[1] if i!=y],k):
                        cnt+=1; S=sorted(S0+S1); w=''.join(u[i] for i in S)
                        zx=Z(w,0,sum(i<x for i in S)); zy=Z(w,1,sum(i<y for i in S)); l0,l1=lamf(w,0),lamf(w,1)
                        px=zx+l1-zy; py=zy+l0-zx       # probability that the reward is x, y
                        for c in range(2*N+1): diff[c]+=px*(x<c)+py*(y<c)-rho*(x<c or y<c)
        diff=[a/cnt for a in diff]
        T0=len(C['blocks'][0]['type'])//2; sos=[F(0)]*(2*N+1); m=0
        for A0 in combinations(P[0],T0):
            for A1 in combinations(P[1],T0):
                m+=1; S=sorted(A0+A1); w=''.join(u[i] for i in S); rest=[i for i in range(2*N) if i not in S]; r=N-T0
                for c in range(2*N+1):
                    for Q,fl,s in blocks.get((w,sum(i<c for i in S)),[]):
                        id_={i:fl[(int(u[i])^s,sum(q<i for q in S),'a' if i<c else 'b')] for i in rest}
                        for i in rest:
                            for j in rest:
                                if i!=j: sos[c]+=Q[id_[i]][id_[j]]/(r*((r-1) if u[i]==u[j] else r))
        for c in range(2*N+1):
            sl=diff[c]-sos[c]/m; assert sl>=0,(u,c,sl); rows+=1
            if sl==0: zero+=1
            elif mins is None or sl<mins: mins=sl
    print(fn,'VERIFIED rho =',rho,'k =',k,'N =',N,'rows',rows,'zero slacks',zero,'smallest positive slack',float(mins),'blocks',len(C['blocks']))
main(sys.argv[1])
