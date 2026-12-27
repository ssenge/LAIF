# EXACT (Fractions). Exact maximum over all chords with D>0 and all z of (c(z)-R)/(R+nu z).
# Certificates: potentials p with x_e=max(0,p_t-p_h) satisfying flow conservation, checked exactly on each linear piece.
from fractions import Fraction as Q
import sys, time
def grid(m,n):
    f=lambda i,j:i*(n+1)+j
    return (m+1)*(n+1),[(f(i,j),f(i,j+1)) for i in range(m+1) for j in range(n)]+[(f(i,j),f(i+1,j)) for i in range(m) for j in range(n+1)]
def linsolve(A,B):          # A square, B list of rhs rows; Gauss-Jordan
    k=len(A);M=[A[i][:]+B[i][:] for i in range(k)]
    for c in range(k):
        q=next(r for r in range(c,k) if M[r][c]!=0);M[c],M[q]=M[q],M[c]
        iv=1/M[c][c];M[c]=[x*iv if x else x for x in M[c]]
        for r in range(k):
            if r!=c and M[r][c]!=0:
                f=M[r][c];M[r]=[a-f*b if b else a for a,b in zip(M[r],M[c])]
    return [row[k:] for row in M]
def solveF(V,E,F,rhss):
    """potentials for conducting set F, sink V-1 grounded; nodes not linked to the sink are returned as None"""
    adj=[[] for _ in range(V)]
    for e in F: a,b=E[e];adj[a].append(b);adj[b].append(a)
    seen={V-1};st=[V-1]
    while st:
        for b in adj[st.pop()]:
            if b not in seen: seen.add(b);st.append(b)
    nod=sorted(seen-{V-1});ix={w:i for i,w in enumerate(nod)};k=len(nod)
    A=[[Q(0)]*k for _ in nod]
    for w in nod:
        for b in adj[w]:
            A[ix[w]][ix[w]]+=1
            if b in ix:A[ix[w]][ix[b]]-=1
    for r in rhss:
        if any(r[w]!=0 for w in range(V) if w not in seen): return None
    X=linsolve(A,[[r[w] for r in rhss] for w in nod])
    out=[]
    for q in range(len(rhss)):
        p=[None]*V;p[V-1]=Q(0)
        for w in nod:p[w]=X[ix[w]][q]
        out.append(p)
    return out
def fill(V,E,p):            # idle nodes: min over out-neighbours, reverse topological order (ids increase along edges)
    p=p[:]
    for w in range(V-1,-1,-1):
        if p[w] is None:p[w]=min(p[b] for a,b in E if a==w)
    return p
def newton(V,E,F,r):
    for _ in range(80):
        S=solveF(V,E,F,[r])
        if S is None:return None
        p=fill(V,E,S[0]);G=frozenset(e for e,(a,b) in enumerate(E) if p[a]>p[b])
        if G==F:return F
        F=G
    return None
def best(m,n):
    V,E=grid(m,n);N=m+n;lev=[w//(n+1)+w%(n+1) for w in range(V)]
    full=frozenset(range(len(E)))
    # inverse of grounded Laplacian
    I=[[Q(int(i==j)) for i in range(V)] for j in range(V-1)]
    G=solveF(V,E,full,I)    # G[j][w]: potential at w for unit in at j, out at sink
    G.append([Q(0)]*V)
    p0=G[0];R=p0[0];assert all(p0[a]>p0[b] for a,b in E)
    C=[]
    for u in range(V):
        for v in range(V):
            D=lev[v]-lev[u];al=p0[v]-p0[u]
            if D>0 and al>0 and (u,v)<=(V-1-v,V-1-u):
                rho=G[u][u]+G[v][v]-2*G[u][v];nu=Q(N,D)
                C.append((al/(R+nu*(al+rho)),u,v,nu,al,rho))
    C.sort(reverse=True);B=(Q(0),);fails=0;npro=0
    r0=[Q(0)]*V;r0[0]=Q(1);r0[-1]=Q(-1)
    for ub,u,v,nu,al,rho in C:
        if ub<=B[0]:break
        npro+=1;y=Q(0);F=full;dr=[Q(0)]*V;dr[u]-=1;dr[v]+=1
        while y<1:
            # rest of the range cannot beat: bound increases in y, so only global UB prunes
            F2=None;step=Q(1,1000)
            while F2 is None or True:
                yy=min(y+step,(y+1)/2);r=[a+yy*b for a,b in zip(r0,dr)]
                F2=newton(V,E,F,r)
                if F2 is None: step/=7
                else:
                    pa,pb=solveF(V,E,F2,[r0,dr])
                    # valid interval of this piece
                    lo,hi=Q(0),Q(1)
                    def cons(c0,c1):   # c0+c1*y>=0
                        nonlocal lo,hi
                        if c1>0:lo=max(lo,-c0/c1)
                        elif c1<0:hi=min(hi,-c0/c1)
                    # idle nodes: feasible iff for live a ->idle path-> live b: p_a<=p_b ; edges among live nodes by sign
                    live=[q is not None for q in pa]
                    for e,(a,b) in enumerate(E):
                        if live[a] and live[b]:
                            s=1 if e in F2 else -1;cons(s*(pa[a]-pa[b]),s*(pb[a]-pb[b]))
                    for a in range(V):
                        if not live[a]:continue
                        st=[b for x,b in E if x==a and not live[b]];seen=set(st)
                        while st:
                            w=st.pop()
                            for x,b in E:
                                if x==w and b not in seen:
                                    seen.add(b)
                                    if live[b]:cons(pa[b]-pa[a],pb[b]-pb[a])
                                    else:st.append(b)
                    if lo<=y<hi: break
                    step/=7
                if step<Q(1,10**9): fails+=1;hi=None;break
            if hi is None:break
            z=lambda t:(pa[v]-pa[u])+t*(pb[v]-pb[u]);c=lambda t:pa[0]+t*pb[0]
            for t in (y,hi):
                val=(c(t)-R)/(R+nu*z(t))
                if val>B[0]:B=(val,divmod(u,n+1),divmod(v,n+1),t,z(t))
            y=hi;F=F2
    mx=max(p0[v]-p0[u] for u in range(V) for v in range(V) if lev[v]>lev[u])
    return R,mx,len(C),npro,(C[0][0] if C else None),B,fails
if __name__=='__main__':
    for s in sys.argv[1:]:
        m,n=map(int,s.split('x'));t=time.time();R,mx,k,npro,ub,B,fl=best(m,n)
        print(s,'R=',R,'maxalpha=%s(%.5f)'%(mx if len(str(mx))<25 else '..',mx),'chords',k,'walked',npro,'fails',fl,'%.1fs'%(time.time()-t))
        if k:print('    max ratio-1 =',B[0],'~%.7f'%B[0],'u',B[1],'v',B[2],'y=',B[3],'~%.4f'%B[3],'z~%.4f'%B[4],flush=True)
