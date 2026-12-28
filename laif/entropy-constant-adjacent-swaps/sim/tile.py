# checks that the verified cells cover {1<=V<=Vmax, 0<=y<=ymax(V)}.  usage: tile.py m n [m n ...]
import sys,json,os; sys.path.insert(0,sys.path[0]); import fc,verify as ve; from flint import arb
def cells(m,n):
    d=sys.path[0]; L=lambda f:json.load(open(f'{d}/{f}_{m}_{n}.json')) if os.path.exists(f'{d}/{f}_{m}_{n}.json') else None
    out=[(*v['cell'],'ver') for v in L('ver') or [] if v['ok']]
    for f in ('mu','mus'): out+=[(*x['cell'],f) for x in (L(f) or dict(done=[]))['done']]
    l=L('loc2'); out+=[(1.,l['V1'],x[0],x[1],'loc') for x in l['done']] if l else []; return out
def run(m,n):
    r=ve.R(m,n); c=fc.C(m,n); cs=cells(m,n); Vm=ve.hi(arb(m*(m-1))**r.t); br=sorted({1.,Vm}|{x for q in cs for x in q[:2] if 1<=x<Vm}); bad=[]
    for a,b in zip(br,br[1:]):
        if b-a<1e-15: continue
        c.setV(a,min(b,c.Vmax)); c.amax*=1-1e-4; _,_,am=r.caps(c,b); ym=min(am*am,am*(m-1)/m); y=0.   # caps() rechecks the cap in arb
        for q in sorted((q for q in cs if q[0]<=a and q[1]>=b),key=lambda q:q[2]):
            if q[2]<=y: y=max(y,q[3])
        if y<ym: bad.append((a,b,y,ym))
    print((m,n),'cells',{k:sum(q[4]==k for q in cs) for k in ('loc','ver','mu','mus')},'t=%s'%r.t.str(12),'COVERED' if not bad else ('GAPS',len(bad),bad[:4]))
v=list(map(int,sys.argv[1:]))
for i in range(0,len(v),2): run(v[i],v[i+1])
