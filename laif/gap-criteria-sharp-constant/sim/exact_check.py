"""Exact check (fractions only), D = 2, l = 3, 4: explicit non-product weights, all overlaps, K, M and the threshold;
Lemmas 1 and 2; inequality (1) for one model in the one-particle sector on the torus of side 2l+3."""
from fractions import Fraction as F
from itertools import product
E=[(1,0),(0,1)]
def weights(l,c,e):
    A=lambda x:(x+1)*(l-x); B=lambda y:y*(l-y)+c
    u=lambda x,y:A(x)*B(y)*(1+e*A(x)*B(y))
    return [{(x,y):F(u(x,y)) for x in range(l) for y in range(l+1)},{(x,y):F(u(y,x)) for x in range(l+1) for y in range(l)}]
def overlap(a,b,s): return sum(v*b.get((x+s[0],y+s[1]),0) for (x,y),v in a.items())
def constants(w,l):
    q0=[overlap(v,v,(0,0)) for v in w]; disj=[]; touch=[[],[]]
    for j,i,s in product((0,1),(0,1),product(range(-l-1,l+2),repeat=2)):
        if i==j and s==(0,0): continue
        q=overlap(w[j],w[i],s); near={(0,0),E[j]}&{s,(s[0]+E[i][0],s[1]+E[i][1])}
        (touch[j] if near else disj).append(q)
    assert [len(t) for t in touch]==[6,6]
    f=lambda K:max(q0[j]-K+sum(abs(K-q) for q in touch[j]) for j in (0,1))
    K=min([max(disj)]+[q for t in touch for q in t if q>max(disj)],key=f); M=f(K)
    return K,M,l*(l+1)*M/min(sum(v.values()) for v in w)**2
def positive_definite(X):          # Gaussian elimination, all pivots > 0
    n=len(X)
    for k in range(n):
        if X[k][k]<=0: return False
        for i in range(k+1,n):
            if X[i][k]:
                r=X[i][k]/X[k][k]
                for j in range(i,n): X[i][j]-=r*X[k][j]      # upper triangle only
                X[i][k]=0
        for i in range(k+1,n):
            for j in range(k+1,i): X[i][j]=X[j][i]
    return True
def inequality(w,K,M,l):
    L=2*l+3; V=[(F(3,5),F(-4,5)),(F(5,13),F(-12,13))]; ix=lambda x,y:(x%L)*L+y%L; n=L*L
    def form(edges):               # sum of weight * |v><v| as a sparse matrix
        m={}
        for x,y,j,c in edges:
            p=[(ix(x,y),V[j][0]),(ix(x+E[j][0],y+E[j][1]),V[j][1])]
            for (a,s),(b,t) in product(p,p): m[a,b]=m.get((a,b),0)+c*s*t
        return m
    def square(m):
        row={}
        for (a,b),v in m.items(): row.setdefault(a,[]).append((b,v))
        out={}
        for a in row:
            for b,v in row[a]:
                for c,u in row.get(b,[]): out[a,c]=out.get((a,c),0)+v*u
        return out
    H=form((x,y,j,1) for x in range(L) for y in range(L) for j in (0,1))
    X=[[F(0)]*n for _ in range(n)]
    for (a,b),v in H.items(): X[a][b]+=M*v
    for (a,b),v in square(H).items(): X[a][b]+=K*v
    W2=square(form((x,y,j,c) for j in (0,1) for (x,y),c in w[j].items()))
    for (a,b),v in W2.items():
        for s,t in product(range(L),repeat=2):
            X[ix(a//L+s,a%L+t)][ix(b//L+s,b%L+t)]-=v
    return X
if __name__=='__main__':
    for l,c,e in ((3,F(5,2),F(-1,40)),(4,F(5,2),F(-1,100))):
        w=weights(l,c,e); assert min(min(v.values()) for v in w)>=0
        K,M,t=constants(w,l); g=lambda a,b:sum((a.get(x,0)-b.get(x,0))**2 for x in set(a)|set(b))
        for j in (0,1): assert g(w[j],{(x+E[j][0],y+E[j][1]):v for (x,y),v in w[j].items()})<=2*M      # Lemma 1
        assert g(w[0],w[1])<=4*M                                                                         # Lemma 2
        print('l =',l,' t =',t,' l^2 t =',float(l*l*t),end=' ',flush=True)
        if l==3: assert positive_definite(inequality(w,K,M,l)); print(' inequality (1) verified on',(2*l+3)**2,'sites',end='')
        print()
    print('all checks passed')
