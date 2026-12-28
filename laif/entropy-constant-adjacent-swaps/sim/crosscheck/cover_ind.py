# own coverage test: only cells accepted by ind.py / indloc.py count.  {1<=V<=(m(m-1))^t, 0<=y<=ymax(V)}, ymax=min(am^2,am(m-1)/m) with own cap am(Vb)
import json,sys
from ind import params,caps,load,HERE,CD
P=[(4,4),(5,5),(4,6),(6,6),(5,7),(7,7),(4,8),(6,8),(8,8),(5,9),(7,9),(9,9),(4,10),(6,10),(8,10),(10,10)]; tot=0; allok=True
for m,n in P:
    r=params(m,n,0,0); res=json.load(open(f'{HERE}/ind_{m}_{n}.json')); L=load(m,n); C=[c[2] for c in L if res.get(f'{c[0]}{c[1]}',['x'])[0]=='ok']; d=json.load(open(f'{CD}loc2_{m}_{n}.json')); q=json.load(open(f'{HERE}/indloc_{m}_{n}.json')); nl=0
    for i,x in enumerate(d['done']):
        if q.get(str(i),[False])[0]: C.append([1.,d['V1'],x[0],x[1]]); nl+=1
    Vm=(m*(m-1))**r.ft*(1-1e-15); br=sorted({1.,Vm}|{v for c in C for v in c[:2] if 1<v<Vm}); gaps=[]
    for a,b in zip(br,br[1:]):
        am=caps(m,r.fs,b)[3]; ym=min(am*am,am*(m-1)/m); y=0.
        for c in sorted((c for c in C if c[0]<=a and c[1]>=b),key=lambda c:c[2]):
            if c[2]<=y: y=max(y,c[3])
        if y<ym*(1-1e-13): gaps.append((a,b,y,ym))
    tot+=len(C); allok&=not gaps; print((m,n),'accepted Kinds %d of %d, small y %d of %d'%(len(C)-nl,len(L),nl,len(d['done'])),'COVERED' if not gaps else ('GAPS',len(gaps),gaps[:2]), 'boxes %d'%sum(z[1] for z in res.values() if z[0]=='ok'))
print('total cells',tot,'all covered',allok)
