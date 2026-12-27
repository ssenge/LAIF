"""The graphs of Theorem A (README.md): largest family of failure sets whose surviving routes are pairwise disjoint and never meet a failed link."""
import itertools as I
def Gl(l):
    N=lambda j:'a%d'%(j+1) if j+1<l else 't'
    v=lambda j:'t' if j==l else 'v%d'%j
    H={('u','p'),('u','q'),('p','v1'),('p','b1'),('q','v1'),('q','b1')}
    for j in range(1,l): H|={('b%d'%j,N(j)),(v(j),v(j+1))}
    for j in range(2,l): H|={('a%d'%j,'b%d'%j),('a%d'%j,v(j))}
    X={x for e in H for x in e}-{'t'}
    return H|{(x,'s') for x in X}|{('s','u')}
def valid(G,s,t):
    def cl(A,x):
        S={x};q=[x]
        for z in q:
            for a,b in A:
                if a==z and b not in S:S.add(b);q.append(b)
        return S
    r=[]
    for k in range(3):
        for F in I.combinations(sorted(G),k):
            A=G-set(F)
            if all(t in cl(A,x) for x in cl(A,s)): r.append(frozenset(F))
    return r
def walks(G,F,t):                                     # H-walks u..t (H acyclic)
    H={e for e in G if 's' not in e and e not in F}
    f=lambda x:[(t,)] if x==t else [(x,)+w for a,b in H if a==x for w in f(b)]
    return f
def famA(G,l,t='t',first='u'):
    """all valid 2-sets whose surviving walks avoid both tails; min hitting set & disjoint packing"""
    r={}
    for F in valid(G,'s',t):
        if any(a=='s' for a,_ in F): continue
        W=walks(G,F,t)(first)
        if W and all(a not in w for a,_ in F for w in W): r[F]=frozenset(W)
    return r
def packing(sets):
    best=[]
    def rec(i,ch,un):
        nonlocal best
        if len(ch)>len(best): best=ch
        if i==len(sets) or len(ch)+len(sets)-i<=len(best): return
        if not un&sets[i]: rec(i+1,ch+[sets[i]],un|sets[i])
        rec(i+1,ch,un)
    rec(0,[],frozenset()); return len(best)
if __name__=='__main__':
    for l in range(2,7):
        G=Gl(l); S=sorted(set(famA(G,l).values()),key=len); k=packing(S); n=len({x for e in G for x in e})
        assert n==3*l+1 and k==l+2; print('l',l,'nodes',n,'failure sets with pairwise disjoint hidden routes',k)
