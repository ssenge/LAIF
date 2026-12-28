# float: cover the (V,y) domain by certificates, resumable. usage: cover.py m n V1 ymin ratio seconds
import sys,json,os,time,numpy as np
sys.path.insert(0,sys.path[0]); from fc import *; from cp import optimise
m,n=map(int,sys.argv[1:3]); V1,ymin,ratio,sec=map(float,sys.argv[3:7]); gr=float(sys.argv[7]) if len(sys.argv)>7 else 1.35; T0=time.time(); fn=f'{sys.path[0]}/cov_{m}_{n}.json'
c=C(m,n); st=json.load(open(fn)) if os.path.exists(fn) else dict(todo=None,done=[],fail=[])
if st['todo'] is None:
    td=[]; Vs=[1,V1]
    while Vs[-1]<c.Vmax: Vs.append(min(c.Vmax,1+(Vs[-1]-1)*gr if Vs[-1]<1.6 else c.Vmax))
    for a,b in zip(Vs,Vs[1:]):
        c.setV(a,b); ym=min(c.amax**2,c.amax*(m-1)/m)
        ys=[ymin] if a==1 else [0,.04]
        while ys[-1]<ym: ys.append(min(ym,ys[-1]*ratio if a==1 else ys[-1]*1.6))
        td+=[[a,b,y,z,0] for y,z in zip(ys,ys[1:])]
    st['todo']=[q for q in td if q[0]==1] if 'one' in sys.argv else td
while st['todo'] and time.time()-T0<sec:
    a,b,y,z,dep=st['todo'].pop(0); c.setV(a,b); import maj; c.setK(maj.tau_of(m,n,a,y,z)); ysn=[y,(y+z)/2 if a>1 else (y*z)**.5,z]
    v,par=-9.,None
    if a==1:
        q=optimise(c,ysn,0.,25,16); v,par=q[:2]
        for N in (33,61):
            if par and v>0: v=solve(c,ysn,*par[:3],N)[0]
    else:
        for th in (0.,.03,.06,.1,.2):
            q=optimise(c,ysn,th,27,12,good=1.); 
            if q[1] and q[0]>.1:
                w=solve(c,ysn,*q[1][:3],61,None,None,*q[1][3:])[0]
                if w>v: v,par=w,q[1]
            elif q[0]>v: v=q[0]
            if v>.4: break
    ok=par is not None and v>(.008 if a==1 else .06)
    if ok: st['done'].append([a,b,y,z,v,*map(float,par)])
    elif dep<9:
        if a>1 and dep%2==0: st['todo'][:0]=[[a,(a+b)/2,y,z,dep+1],[(a+b)/2,b,y,z,dep+1]]
        else: mid=(y+z)/2; st['todo'][:0]=[[a,b,y,mid,dep+1],[a,b,mid,z,dep+1]]
    else: st['fail'].append([a,b,y,z,v])
    print('%.4f %.4f y %.4f %.4f dep %d val %.3f'%(a,b,y,z,dep,v),flush=True); json.dump(st,open(fn,'w'))
print('todo',len(st['todo']),'done',len(st['done']),'fail',st['fail'])
