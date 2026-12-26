# search only: rerun the LP branch and bound, STORE rounded multipliers per leaf. resumable. gen.py SECONDS
import sys,time,json,os,pickle;sys.path.insert(0,'.');import bb2,numpy as np
T=float(sys.argv[1]);t0=time.time()
ob=bb2.Rule.bound
def nb(s,alo,ahi,rlo,rhi,lo,hi,D):
    v=ob(s,alo,ahi,rlo,rhi,lo,hi,D)
    if v>=bb2.TAU: s.leaf.append((alo.tolist(),ahi.tolist(),{k:np.array(D[k]) for k in('la','be','de','ka','et')}))
    return v
bb2.Rule.bound=nb;oi=bb2.Rule.__init__
def ni(s,Y): oi(s,Y);s.leaf=[];ni.last=s
bb2.Rule.__init__=ni
L=[json.loads(l) for l in open('cover.jsonl')]
for i,l in enumerate(L):
    f='leaf/%03d.pkl'%i
    if os.path.exists(f): continue
    if time.time()-t0>T: break
    a,b=l['lo'],l['hi'];r=bb2.prove(a/1e5,b/1e5,30)
    if not r[0]: print('FAIL',i,r);break
    s=ni.last;Q=2.**40;out=[]
    for alo,ahi,D in s.leaf: out.append((alo,ahi,{k:np.rint(D[k]*Q).astype(np.int64) for k in D}))
    pickle.dump(dict(lo=a,hi=b,Y=np.rint(bb2.rule((a/1e5+b/1e5)/2)*1e5).astype(int).tolist(),leaf=out),open(f,'wb'))
print('at',i,'files',len(os.listdir('leaf')),round(time.time()-t0,1))
