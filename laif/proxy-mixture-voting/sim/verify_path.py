# Exact check of the leaf files of search_path.py. Usage: verify_path.py q P Q file.gz [file.gz ...]     (integers only, no code shared with the search)
# (1) the leaves cover all cases, (2) every leaf has a nonnegative integer combination of its inequalities that is impossible for w,p in [0,1].
if not __debug__: raise SystemExit('do not use -O: the checks are assert statements')
import sys, gzip, json
q,P,Q=map(int,sys.argv[1:4]); sys.setrecursionlimit(10000)
pairs=[(a,b) for a in range(q) for b in range(a+1,q)]; pv=[(j,k) for j in range(q) for k in range(q) if j!=k]; n=len(pairs)+len(pv)
def value(t,w,p):                      # left minus right side of the inequality named t, and whether it is strict; Q*lam = P
    n=t[0]
    if n=='T': _,a,b,c=t; assert len({a,b,c})==3; return w[a][c]-w[a][b]-w[b][c]+1,0
    if n=='Y': assert 1<=t[1]<q; return w[q-1][0]-w[t[1]-1][t[1]],0
    j,k=t[1:3]; i=(j-1)%q; assert j!=k
    if n=='N': assert k!=i; return Q*w[i][j]-P*w[k][i],1
    if n=='n': assert k!=i; return P*w[k][i]-Q*w[i][j],0
    if n=='c': return p[j,k]-w[j][k],0
    if n=='d': return Q*w[k][j]-P*p[j,k],1
    v=t[3]; assert v not in (j,k) and 0<=v<q
    if n=='s': return p[j,k]-w[v][k],0
    if n=='o': return w[v][k]-p[j,k],1
    if n=='u': return Q*w[v][j]-P*p[j,k],1
    assert 0,t
def point(x):
    w=[[None]*q for _ in range(q)]
    for (a,b),y in zip(pairs,x): w[a][b]=y; w[b][a]=1-y
    return w,dict(zip(pv,x[len(pairs):]))
cache={}
def coeffs(t):                         # affine form by evaluation at 0 and at the unit vectors
    if t not in cache:
        c,s=value(t,*point([0]*n)); g=[]
        for e in range(n):
            x=[0]*n; x[e]=1; g.append(value(t,*point(x))[0]-c)
        cache[t]=(g,c,s)
    return cache[t]
def allowed(path):
    S={('Y',j) for j in range(1,q)}
    for j in range(q): S|={('c',j,(j-1)%q),('d',j,(j-1)%q)}
    for d in path:
        j,k=d[:2]
        if len(d)==3: S|={('N',j,k)} if d[2]=='N' else {('n',j,k),('c',j,k),('d',j,k)}
        else: S|={('s',j,k,d[2])} if d[3]=='S' else {('o',j,k,d[2]),('u',j,k,d[2])}
    return S
def leaf(path,cert):
    A=allowed(path); g=[0]*n; c=0; strict=False
    for t,y in cert:
        t=tuple(t); assert isinstance(y,int) and y>0; assert t[0]=='T' or t in A,(t,path)
        G,k,s=coeffs(t); c+=y*k; strict|=bool(s)
        for e,x in enumerate(G):
            if x: g[e]+=y*x
    top=c+sum(x for x in g if x>0); assert top<0 or (top==0 and strict),(path,top)
leaves={}
for f in sys.argv[4:]:
    for line in gzip.open(f,'rt'):
        l=json.loads(line); path=tuple(tuple(d) for d in l[0])
        if path in leaves: continue
        assert l[1] not in (None,'open','unresolved'),('leaf without certificate',path)
        leaf(path,l[1]); leaves[path]=1
def cover(L,h,state):                  # L = leaves with a common prefix of length h
    if any(len(x)==h for x in L): assert len(L)==1; return 1
    keys={x[h][:-1] for x in L}; assert len(keys)==1; d=keys.pop(); j,k=d[:2]; assert j!=k and 0<=j<q and 0<=k<q
    if len(d)==2: names='NC'; assert k!=(j-1)%q and d not in state
    else: names='SU'; assert (k==(j-1)%q or state.get((j,k))=='C') and d[2] not in (j,k) and 0<=d[2]<q
    assert {x[h][-1] for x in L}==set(names),('case missing',L[0][:h],d); m=0
    for s in names: m+=cover([x for x in L if x[h][-1]==s],h+1,{**state,d:s} if len(d)==2 else state)
    return m
m=cover(list(leaves),0,{}); assert m==len(leaves)
print(f'q={q} lam={P}/{Q}: complete tree, {m} leaves, all exact certificates valid; longest path {max(map(len,leaves))}')
