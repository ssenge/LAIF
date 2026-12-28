# Search for a cycle 0->1->...->q-1->0 of bad pairs at lam = P/Q, with triangle constraints. Usage: search_path.py q P Q [procs] [part parts] [outfile] [options]
# Formulation: for each ordered pair (j,k), i=j-1:  N: w_ij > lam w_ki (only k != i)   or
#   C: some number p with w_jk <= p, w_kj > lam p and for every other v: (S) w_vk <= p  or  (U) w_vk > p and w_vj > lam p.
# p is a variable of the linear program, branching is on N/C and on S/U. Floating point only guides; each leaf is closed by an exact integer combination.
import sys, time, json, gzip, os
from fractions import Fraction as F
import numpy as np, highspy
from multiprocessing import Pool

q,P,Q=map(int,sys.argv[1:4]); procs=int(sys.argv[4]) if len(sys.argv)>4 else 1
part,parts=(int(sys.argv[5]),int(sys.argv[6])) if len(sys.argv)>6 else (0,1)
out=sys.argv[7] if len(sys.argv)>7 else None
opt=set(sys.argv[8:]); SYM='nosym' not in opt; STOP='stop' in opt; NODET='noT' in opt
LIMIT=float(next((o[6:] for o in opt if o.startswith('limit=')),'1e9')); K=int(next((o[2:] for o in opt if o.startswith('k=')),'1000'))
NW=q*(q-1)//2; IDX={}
for a in range(q):
    for b in range(a+1,q): IDX[a,b]=len(IDX)
PV={}
for j in range(q):
    for k in range(q):
        if j!=k: PV[j,k]=NW+len(PV)
NV=NW+len(PV); DEL=NV
def lin(*terms):                       # terms (coef, 'w',a,b) or (coef,'p',j,k) or (coef,)
    r={}; c=0
    for t in terms:
        if len(t)==1: c+=t[0]; continue
        x,kind,a,b=t
        if kind=='p': v=PV[a,b]; r[v]=r.get(v,0)+x
        elif a<b: v=IDX[a,b]; r[v]=r.get(v,0)+x
        else: v=IDX[b,a]; r[v]=r.get(v,0)-x; c+=x
    return {v:x for v,x in r.items() if x},c
def row(t):                            # tag -> (strict, coefs, const), meaning coefs.x+const >= 0 or > 0
    n=t[0]
    if n=='T': _,a,b,c=t; return (0,)+lin((1,'w',a,c),(-1,'w',a,b),(-1,'w',b,c),(1,))
    if n=='Y': j=t[1]; return (0,)+lin((1,'w',q-1,0),(-1,'w',j-1,j))
    j,k=t[1],t[2]; i=(j-1)%q
    if n=='N': return (1,)+lin((Q,'w',i,j),(-P,'w',k,i))
    if n=='n': return (0,)+lin((P,'w',k,i),(-Q,'w',i,j))
    if n=='c': return (0,)+lin((1,'p',j,k),(-1,'w',j,k))
    if n=='d': return (1,)+lin((Q,'w',k,j),(-P,'p',j,k))
    v=t[3]
    if n=='s': return (0,)+lin((1,'p',j,k),(-1,'w',v,k))
    if n=='o': return (1,)+lin((1,'w',v,k),(-1,'p',j,k))
    if n=='u': return (1,)+lin((Q,'w',v,j),(-P,'p',j,k))
ROOT=[]
if not NODET:
    for a in range(q):
        for b in range(q):
            for c in range(q):
                if len({a,b,c})==3 and a==min(a,b,c) : ROOT.append(('T',a,b,c)); ROOT.append(('T',b,c,a)); ROOT.append(('T',c,a,b))
    ROOT=list(dict.fromkeys(ROOT))
    # w_ac >= w_ab+w_bc-1 is the same for the three rotations of (a,b,c)
    seen={}; 
    for t in ROOT: s,r,c=row(t); seen.setdefault((tuple(sorted(r.items())),c),t)
    ROOT=list(seen.values())
if SYM: ROOT+=[('Y',j) for j in range(1,q)]
for j in range(q): ROOT+=[('c',j,(j-1)%q),('d',j,(j-1)%q)]
def rows_of(d):                        # rows added by a decision
    j,k=d[0],d[1]
    if d[-1]=='N': return [('N',j,k)]
    if d[-1]=='C': return ([('n',j,k)] if k!=(j-1)%q else [])+[('c',j,k),('d',j,k)]
    if d[-1]=='S': return [('s',j,k,d[2])]
    return [('o',j,k,d[2]),('u',j,k,d[2])]
CACHE={}
def frow(t):
    if t not in CACHE:
        s,r,c=row(t); m=max(abs(x) for x in r.values()); idx=list(r); val=[r[v]/m for v in idx]
        if s: idx.append(DEL); val.append(-1.0)
        CACHE[t]=(-c/m,np.array(idx,dtype=np.int32),np.array(val,dtype=np.float64),m)
    return CACHE[t]
class LP:
    def __init__(s):
        h=s.h=highspy.Highs(); h.setOptionValue('output_flag',False); h.setOptionValue('presolve','off'); h.setOptionValue('threads',1); h.setOptionValue('solver','simplex')
        for v in range(NV): h.addCol(0.0,0.0,1.0,0,np.array([],dtype=np.int32),np.array([],dtype=np.float64))
        h.addCol(-1.0,-10.0,1.0,0,np.array([],dtype=np.int32),np.array([],dtype=np.float64))
        s.tags=[]; s.add(ROOT); s.n=0
    def add(s,tags):
        for t in tags:
            lo,idx,val,_=frow(t); s.h.addRow(lo,highspy.kHighsInf,len(idx),idx,val)
        s.tags+=tags
    def cut(s,n):
        m=len(s.tags)
        if m>n: s.h.deleteRows(m-n,np.arange(n,m,dtype=np.int32)); del s.tags[n:]
    def solve(s):
        s.n+=1; s.h.run()
        if s.h.getModelStatus()!=highspy.HighsModelStatus.kOptimal:
            s.h.clearSolver(); s.h.run(); assert s.h.getModelStatus()==highspy.HighsModelStatus.kOptimal, s.h.getModelStatus()
        return -s.h.getInfo().objective_function_value
def exact_ok(tags,ys):                 # integers/fractions y >= 0: sum y*(row) = g.x + c; contradiction if sup over [0,1]^n <= 0 and a strict row is used, or sup < 0
    g={}; c=0; st=False
    for t,y in zip(tags,ys):
        if y<0: return False
        if y==0: continue
        s,r,k=row(t); c+=y*k; st|=bool(s)
        for v,x in r.items(): g[v]=g.get(v,0)+y*x
    sup=c+sum(x for x in g.values() if x>0)
    return sup<0 or (sup==0 and st)
def certificate(lp):
    du=lp.h.getSolution().row_dual; tags=[];ys=[]
    for t,y in zip(lp.tags,du):
        if abs(y)>1e-9: tags.append(t); ys.append(abs(y)/frow(t)[3])
    for B in (12,24,40):
        yi=[round(y*2**B) for y in ys]
        if exact_ok(tags,yi): return [(t,y) for t,y in zip(tags,yi) if y]
    # exact solve: keep the zero pattern of g, normalise the sum over strict rows
    g={}
    for t,y in zip(tags,ys):
        for v,x in row(t)[1].items(): g[v]=g.get(v,0)+y*x
    eq=[v for v,x in g.items() if abs(x)<1e-8]; n=len(tags); M=[]
    for v in eq: M.append([F(row(t)[1].get(v,0)) for t in tags]+[F(0)])
    M.append([F(frow(t)[3]) if row(t)[0] else F(0) for t in tags]+[F(1)])
    piv=[];r=0
    order=sorted(range(n),key=lambda c:-ys[c])
    for c in order:
        p=next((k for k in range(r,len(M)) if M[k][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; d=M[r][c]; M[r]=[x/d for x in M[r]]
        for k in range(len(M)):
            if k!=r and M[k][c]!=0: e=M[k][c]; M[k]=[x-e*y for x,y in zip(M[k],M[r])]
        piv.append(c); r+=1
        if r==len(M): break
    free=[c for c in range(n) if c not in piv]; sol=[F(0)]*n
    for c in free: sol[c]=F(ys[c]).limit_denominator(1000)
    for k,c in enumerate(piv): sol[c]=M[k][n]-sum(M[k][f]*sol[f] for f in free)
    if exact_ok(tags,sol):
        L=1
        for y in sol: L=L*y.denominator//__import__('math').gcd(L,y.denominator)
        return [(t,int(y*L)) for t,y in zip(tags,sol) if y]
    return None
def full(x):
    w=np.zeros((q,q))
    for (a,b),v in IDX.items(): w[a,b]=x[v]; w[b,a]=1-x[v]
    return w
lam=P/Q
def candidates(x,state):               # disjunctions violated at x, with a size of the violation
    w=full(x); res=[]
    for j in range(q):
        i=(j-1)%q
        for k in range(q):
            if k==j: continue
            st=state.get((j,k)); 
            if k==i and st is None: st={}
            if st=='N': continue
            if st is None:
                na=lam*w[k,i]-w[i,j]
                if na<-1e-9: continue
                R={j}; todo=[j]
                while todo:
                    a=todo.pop()
                    for b in range(q):
                        if b not in R and w[b,j]<=lam*w[a,k]+1e-9: R.add(b); 
                        else: continue
                        if b!=k: todo.append(b)
                if k in R: res.append((min(na,lam*w[j,k]-w[k,j]+0.3),(j,k)))
            else:
                p=x[PV[j,k]]
                for v in range(q):
                    if v in (j,k) or v in st: continue
                    m=min(w[v,k]-p,lam*p-w[v,j])
                    if m>-1e-9: res.append((m+0.3,(j,k,v)))
    res.sort(key=lambda t:-t[0]); return res
def kids(d): return [d+('N',),d+('C',)] if len(d)==2 else [d+('S',),d+('U',)]
def apply(state,d):
    s=dict(state)
    if d[-1]=='N': s[d[:2]]='N'
    elif d[-1]=='C': s[d[:2]]={}
    else: s[d[:2]]=dict(s.get(d[:2]) or {}); s[d[:2]][d[2]]=d[3]
    return s
class Found(Exception): pass
def search(lp,path,state,emit,depth=None,open_=None):
    """rows of path are in lp. Returns nothing; emits leaves."""
    if depth is not None and len(path)>=depth: open_.append(path); return
    if time.time()>T1: raise TimeoutError
    base=len(lp.tags); d0=lp.solve()
    if d0<1e-7:
        c=certificate(lp)
        if c is not None: emit(path,c); return
    x=list(lp.h.getSolution().col_value); bas=lp.h.getBasis()
    cand=candidates(x,state)
    if not cand:
        if d0>1e-7:
            emit(path,None,x[:NW]); 
            if STOP: raise Found
            return
        # zero optimum without an exact certificate: branch on any open disjunction, otherwise report as unresolved
        for j in range(q):
            for k in range(q):
                if j==k: continue
                st=state.get((j,k)) or ({} if k==(j-1)%q else None)
                if st is None: cand.append((0,(j,k)))
                elif st!='N': cand+=[(0,(j,k,v)) for v in range(q) if v not in (j,k) and v not in st]
        if not cand: emit(path,'unresolved'); return
    best=None
    for m,d in cand[:K]:
        val=[]
        for c in kids(d):
            lp.add(rows_of(c)); val.append(min(d0,lp.solve())); lp.cut(base); lp.h.setBasis(bas)
        dead=sum(v<1e-7 for v in val)
        sc=(dead,)+((max(val)*-1,) if dead else ((d0-val[0]+1e-6)*(d0-val[1]+1e-6),))
        if best is None or sc>best[0]: best=(sc,d,val)
        if dead==2: break
    _,d,val=best
    for v,c in sorted(zip(val,kids(d)),reverse=STOP):
        lp.add(rows_of(c)); search(lp,path+[c],apply(state,c),emit,depth,open_); lp.cut(base); lp.h.setBasis(bas)
G={}
def work(path):
    if 'lp' not in G: G['lp']=LP()
    lp=G['lp']; lp.cut(len(ROOT)); lp.h.clearSolver(); state={}; n0=lp.n
    for c in path: lp.add(rows_of(c)); state=apply(state,c)
    res=[]
    try: search(lp,list(path),state,lambda *a: res.append(a)); st='ok'
    except Found: st='found'
    except TimeoutError: st='timeout'
    return path,st,res,lp.n-n0
T1=time.time()+LIMIT
def main():
    t=time.time(); lp=LP(); leaves=[]; op=[[]]; depth=0
    want=1 if procs==1 and parts==1 else 64*procs*parts
    while len(op)<want and op:             # frontier, the same in every part because the search is deterministic
        depth+=3; new=[]
        for path in op:
            lp.cut(len(ROOT)); lp.h.clearSolver(); state={}
            for c in path: lp.add(rows_of(c)); state=apply(state,c)
            try: search(lp,list(path),state,lambda *a: leaves.append(a),depth,new)
            except Found: new=[]; break
        op=new
    mine=op[part::parts]
    print(json.dumps(dict(q=q,lam=f'{P}/{Q}',part=[part,parts],frontier=len(op),mine=len(mine),top_leaves=len(leaves),t=round(time.time()-t))),flush=True)
    fo=gzip.open(out,'wt') if out else None
    bad=[];cnt=0;un=0;to=0;nlp=lp.n
    def put(l):
        nonlocal cnt,un
        if l[1] is None: bad.append((l[0],l[2]))
        elif l[1]=='unresolved': un+=1
        else: cnt+=1
        if fo: fo.write(json.dumps(l)+'\n')
    for l in leaves:
        put(l)                             # written by every part, the checker removes duplicates
    done=0
    with Pool(procs) as pool:
        for path,st,res,n in pool.imap_unordered(work,mine):
            for l in res: put(l)
            nlp+=n; done+=1; to+=st=='timeout'
            if st=='timeout' and fo: fo.write(json.dumps([path,'open'])+'\n')
            if st=='found': pool.terminate(); break
            if done%64==0: print(json.dumps(dict(done=done,of=len(mine),leaves=cnt,lps=nlp,t=round(time.time()-t))),flush=True)
    if fo: fo.close()
    print(json.dumps(dict(q=q,lam=f'{P}/{Q}',part=[part,parts],result='counterexample' if bad else 'UNRESOLVED' if un or to else 'closed',leaves=cnt,unresolved=un,timeouts=to,points=len(bad),lps=nlp,t=round(time.time()-t))),flush=True)
    if bad: print(json.dumps(dict(w=bad[0][1])),flush=True)
if __name__=='__main__': main()
