"""Exact (Fraction / sympy) checks of PROOF.md. No floating point.
A: graph certificate, n = 4,...,N (N = argument, default 7): norm form - |f|^2 >= 0 and edge form >= 0 on H_3, by exact LDL^T.
B: all hypergraphs on 4 vertices: exact isometry sum C_pq T_p^T T_q = I on H_3, C psd."""
import itertools,sys
from fractions import Fraction as F
import sympy as sp
def ldl_psd(M):
    M=[r[:] for r in M]; n=len(M)
    for i in range(n):
        d=M[i][i]
        if d<0: return False
        if d==0:
            if any(M[i][j]!=0 for j in range(i,n)): return False
            continue
        for j in range(i+1,n):
            if M[j][i]!=0:
                c=M[j][i]/d
                for k in range(i,n): M[j][k]-=c*M[i][k]
    return True
def space(n):
    ms=list(itertools.combinations_with_replacement(range(n),3)); ix={m:i for i,m in enumerate(ms)}
    rows=[]
    for y,z in itertools.combinations_with_replacement(range(n),2):
        r=[0]*len(ms)
        for x in range(n): r[ix[tuple(sorted((x,y,z)))]]+= (y,z).count(x)+1
        rows.append(r)
    K=[[F(int(v.p),int(v.q)) for v in k] for k in sp.Matrix(rows).nullspace()]
    return ms,ix,K
def restrict(K,Mrows):
    """Gram matrix of sum c*(l.f)^2, Mrows=[(c,{idx:coef})], on basis K."""
    d=len(K); G=[[F(0)]*d for _ in range(d)]
    for c,l in Mrows:
        v=[sum(a*k[i] for i,a in l.items()) for k in K]
        nz=[i for i in range(d) if v[i]!=0]
        for i in nz:
            for j in nz: G[i][j]+=c*v[i]*v[j]
    return G
def add(a,b,s=1):
    r=dict(a)
    for k,v in b.items(): r[k]=r.get(k,F(0))+s*v
    return r
def certificate(n):
    ms,ix,K=space(n); m=n-2; e=lambda *t:{ix[tuple(sorted(t))]:F(1)}
    T={p:[e(x,*p) for x in range(n)] for p in itertools.combinations_with_replacement(range(n),2)}
    fam=[(F(5,9),T[p]) for p in T if p[0]!=p[1]]
    for y in range(n):
        U=[{} for _ in range(n)]
        for z in range(n):
            if z!=y: U=[add(U[x],T[tuple(sorted((y,z)))][x]) for x in range(n)]
        fam+=[(F(1,36),[add(U[x],T[y,y][x],-3) for x in range(n)]),(F(1,4*m),[add(U[x],T[y,y][x]) for x in range(n)])]
    fam.append((F(1,9*m),[e(x,x,x) for x in range(n)]))
    rows=[(F(-1),{i:F(1)}) for i in range(len(ms))]
    for c,g in fam:
        tot={}
        for l in g: tot=add(tot,l); rows.append((c,l))
        rows.append((-c/n,tot))
    normform=restrict(K,rows)
    rows=[(-c/2,add(g[0],g[1],-1)) for c,g in fam]; cl={}
    for t in ms: cl.setdefault(tuple(x for x in t if x>1),[]).append(t)
    for ts in cl.values():
        tot={}
        for t in ts: rows.append((F(1),e(*t))); tot=add(tot,e(*t))
        rows.append((F(-1,len(ts)),tot))
    return ldl_psd(normform),ldl_psd(restrict(K,rows))
def four():
    n=4; ms,ix,K=space(n); prs=list(itertools.combinations_with_replacement(range(n),2)); v=sp.symbols('dd dn do ed ei e2 e1 e0')
    dd,dn,do_,ed,ei,e2,e1,e0=v
    ent=lambda p,q:(dd if p==q else do_) if p[0]==p[1] and q[0]==q[1] else (e2,e1,e0)[2-len(set(p)&set(q))] if p[0]!=p[1] and q[0]!=q[1] else (ed if set(p)&set(q) else ei)
    d=len(K); val={p:[[k[ix[tuple(sorted((x,)+p))]] for x in range(n)] for k in K] for p in prs}
    val={p:[[a-sum(r)/n for a in r] for r in R] for p,R in val.items()}; eqs=set()
    for i in range(d):
        for j in range(i,d):
            co={}
            for p in prs:
                for q in prs:
                    s=ent(p,q); co[s]=co.get(s,F(0))+(sum(a*b for a,b in zip(val[p][i],val[q][j]))+sum(a*b for a,b in zip(val[p][j],val[q][i])))/2
            rhs=sum(a*b for a,b in zip(K[i],K[j])); S=lambda t:sp.Rational(t.numerator,t.denominator)
            eqs.add(sp.expand(sum(S(F(c))*s for s,c in co.items())-S(F(rhs))))
    eqs.discard(0); sol=sp.solve(list(eqs),[x for x in v if x!=dn],dict=True); print("n=4 isometry solutions:",sol)
    for sub in itertools.product([sp.Rational(k,12) for k in range(-12,25)],repeat=2):
        free=sorted(set().union(*[x.free_symbols for x in sol[0].values()]),key=str)
        s={k:x.subs(dict(zip(free,sub))) for k,x in sol[0].items()}; s.update(dict(zip(free,sub)))
        C=[[F(int(sp.Rational(s[ent(p,q)]).p),int(sp.Rational(s[ent(p,q)]).q)) for q in prs] for p in prs]
        if ldl_psd(C): print("psd C:",s); return True
    return False
if __name__=="__main__":
    print("four",four(),flush=True)
    for n in range(4,(int(sys.argv[1]) if len(sys.argv)>1 else 7)+1): print("graph certificate n=%d (norm psd, edge psd):"%n,certificate(n),flush=True)
