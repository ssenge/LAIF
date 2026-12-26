"""LP game for online fractional VC on forests.
Type = history of a component. Constraint per type (leaf-saturation reduction): for every
independent set I: y(I) <= rho*(n-|I|), rho=r-1. usage: lp.py N mode(join|grow) [cap2]"""
import sys,time,numpy as np,highspy
N=int(sys.argv[1]);mode=sys.argv[2];cap=int(sys.argv[3]) if len(sys.argv)>3 else N
t0=time.time()
# type: (n, edges, yvars list per vertex, orbit label per vertex, key, pu,pv)
nv=1 # var0 = rho
one=dict(n=1,E=[],y=[-1],orb=[0],id=0,vi=None)
types=[one];by={1:[one]};nid=1
rows=[] # cover/monotone rows (dict,lo)
def reps(T):
    seen={}
    for i,o in enumerate(T['orb']):
        if o not in seen: seen[o]=i
    return list(seen.values())
for n in range(2,N+1):
    L=[]
    for a in range(1,n//2+1):
        b=n-a
        if mode=='grow' and a>1: continue
        if a>cap: continue
        for i1,T1 in enumerate(by[a]):
            for i2,T2 in enumerate(by[b]):
                if a==b and i2<i1: continue
                for u in reps(T1):
                    for v in reps(T2):
                        same=T1 is T2 and T1['orb'][u]==T2['orb'][v]
                        if T1 is T2 and T1['orb'][v]<T1['orb'][u]: continue
                        y=T1['y']+T2['y']; 
                        E=T1['E']+[(p+a,q+a) for p,q in T2['E']]+[(u,v+a)]
                        yu=nv;nv+=1
                        if same: yv=yu
                        else: yv=nv;nv+=1
                        ou,ov=y[u],y[a+v]
                        y=list(y);y[u]=yu;y[a+v]=yv
                        rows.append(({yu:1,yv:1} if not same else {yu:2},1))
                        for nw,ol in ((yu,ou),(yv,ov)):
                            if ol>=0: rows.append(({nw:1,ol:-1},0))
                        m1=max(T1['orb'])+1
                        # orbits: distinguish by (side,orb, is endpoint). endpoint breaks symmetry inside a side
                        lab=[(0,T1['orb'][w],w==u) for w in range(a)]+[(0 if same else 1,T2['orb'][w],w==v) for w in range(b)]
                        # refine by tree colour-refinement (safe coarse->fine), keeps symmetric copies
                        adj=[[] for _ in range(n)]
                        for p,q in E: adj[p].append(q);adj[q].append(p)
                        # distance to join edge endpoint path labels: iterate
                        c=lab
                        for _ in range(n):
                            c=[(c[w],tuple(sorted(c[z] for z in adj[w]))) for w in range(n)]
                            idx={k:i for i,k in enumerate(sorted(set(c)))}
                            c=[idx[k] for k in c]
                        L.append(dict(n=n,E=E,y=y,orb=c,id=nid,par=(T1['id'],u,T2['id'],v)));nid+=1
    by[n]=L;types+=L
    print(n,len(L),nv,round(time.time()-t0,1),flush=True)
h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
inf=highspy.kHighsInf
for i in range(nv): h.addVar(0,1)
h.changeColCost(0,1.0)
def addrows(R):
    st=[];ix=[];va=[];lo=[]
    for d,l in R:
        st.append(len(ix));lo.append(l)
        for k,c in d.items(): ix.append(k);va.append(c)
    h.addRows(len(R),np.array(lo,float),np.full(len(R),inf),len(ix),np.array(st),np.array(ix),np.array(va,float))
addrows(rows)
# rooted orders
for T in types[1:]:
    adj=[[] for _ in range(T['n'])]
    for p,q in T['E']: adj[p].append(q);adj[q].append(p)
    order=[(0,-1)]
    for w,p in order: order+= [(z,w) for z in adj[w] if z!=p]
    T['ord']=order
def sep(T,x):
    n=T['n'];rho=x[0]
    IN=[x[k]+rho if k>=0 else rho for k in T['y']];OUT=[0.]*n;ch=[[] for _ in range(n)]
    for w,p in reversed(T['ord']):
        if p>=0:
            ch[p].append(w);IN[p]+=OUT[w];OUT[p]+=max(IN[w],OUT[w])
    if max(IN[0],OUT[0])<=rho*n+1e-7: return None
    I=[];st=[(0,IN[0]>=OUT[0])]
    while st:
        w,i=st.pop()
        if i:I.append(w)
        for z in ch[w]: st.append((z,(not i) and IN[z]>=OUT[z]))
    d={0:n-len(I)}
    for w in I:
        k=T['y'][w]
        if k>=0: d[k]=d.get(k,0)-1
    return d
if __name__=='__main__':
    it=0;own={};nr=len(rows)
    while True:
        h.run();x=np.array(h.getSolution().col_value);it+=1
        new=[]
        for T in types[1:]:
            d=sep(T,x)
            if d: own[nr+len(new)]=T;new.append((d,0))
        print('it',it,'r',1+x[0],'cuts',len(new),round(time.time()-t0,1),flush=True)
        if not new:break
        addrows(new);nr+=len(new)
    from fractions import Fraction
    print('r=',1+x[0],Fraction(1+x[0]).limit_denominator(5000))
    du=np.array(h.getSolution().row_dual)
    sup=[(own[i],du[i]) for i in own if abs(du[i])>1e-8]
    print('support',len(sup))
    if len(sup)<60:
        for T,d in sup: print(T['id'],T.get('par'),T['E'],round(d,5),[round(x[k],4) for k in T['y']])
