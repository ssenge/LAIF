# the two tightest small-y cells of (7,7): sub-cells of y one at a time, resumable
import json,sys,time,indloc,os; from ind import *
d=json.load(open(CD+'loc2_7_7.json')); fo='sevens.json'; st=json.load(open(fo)) if os.path.exists(fo) else {}; T0=time.time(); NS=16
for i in (18,19):
    x=d['done'][i]
    for j in range(NS):
        k=f'{i}_{j}'
        if k in st or time.time()-T0>40: continue
        a=x[0]+(x[1]-x[0])*j/NS; b=x[0]+(x[1]-x[0])*(j+1)/NS if j<NS-1 else x[1]; t=time.time(); o=indloc.cell(7,7,0.,d['V1'],[a,b,*x[2:]],N=80,Nsub=1,multi=True); st[k]=[o[0],a,b,str(o[1])[:200],time.time()-t]; json.dump(st,open(fo,'w')); print(k,st[k],flush=True)
print(sum(v[0] for v in st.values()),'of',2*NS)
x=d['done'][19]; e=[x[0]+(x[1]-x[0])*(15+j/6)/16 for j in range(6)]+[x[1]]; e[0]=st['19_15'][1]
for j in range(6):
    k=f'19_15_{j}'
    if (k in st and st[k][0]) or time.time()-T0>45: continue
    o=indloc.cell(7,7,0.,d['V1'],[e[j],e[j+1],*x[2:]],N=240,Nsub=1,multi=True); st[k]=[o[0],e[j],e[j+1],str(o[1])[:200]]; json.dump(st,open(fo,'w')); print(k,st[k],flush=True)
iv=sorted((v[1],v[2]) for v in st.values() if v[0]); y=d['done'][18][0]
for a,b in iv:
    if a<=y: y=max(y,b)
print('cells 18,19 of (7,7) verified on [%r, %r]'%(d['done'][18][0],y),'complete' if y>=.002 else 'INCOMPLETE')
if y>=.002:
    q=json.load(open('indloc_7_7.json')); q['18']=q['19']=[True,'sevens.json']; json.dump(q,open('indloc_7_7.json','w'))
