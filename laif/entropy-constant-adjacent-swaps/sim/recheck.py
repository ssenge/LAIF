# re-verifies all stored certificates of (m,n) with the current code (arb).  usage: recheck.py m n sec   (resumable, chk_m_n.json)
import sys,json,os,time,math; sys.path.insert(0,sys.path[0]); import fc,maj,verify as ve,mucert,rowcert,local2; from flint import arb
m,n=map(int,sys.argv[1:3]); sec=float(sys.argv[3]); T0=time.time(); d=sys.path[0]; c=fc.C(m,n); r=ve.R(m,n); em=ve.emin(m); fo=f'{d}/chk_{m}_{n}.json'; 
import hashlib; H=hashlib.sha256()
for f in ('fc.py','verify.py','mucert.py','rowcert.py','local2.py','maj.py','recheck.py',*(f'{q}_{m}_{n}.json' for q in ('ver','mu','mus','loc2'))):
    if os.path.exists(f'{d}/{f}'): H.update(f.encode()+open(f'{d}/{f}','rb').read())
H=H.hexdigest(); st=json.load(open(fo)) if os.path.exists(fo) else {}
if st.get('sha256')!=H: st=dict(sha256=H,ok=[],bad=[])      # stored progress counts only for unchanged code and certificates
L=lambda f:json.load(open(f'{d}/{f}_{m}_{n}.json')) if os.path.exists(f'{d}/{f}_{m}_{n}.json') else None; have={tuple(z) for z in st['ok']}|{tuple(z) for z in st['bad']}; tot=0
def setc(a,b,y,z): c.setV(a,min(b,c.Vmax)); tau=maj.tau_of(m,n,a,y,z); c.setK(tau); r.setK(arb(tau)); h,w,am=r.caps(c,b); ve.SM[0]=m*z; return h,w,am
def quad1(par,P,cell,mode,am):
    a,b,y,z=cell; A,eta,g,th,p1,wc=par; h,w,am0=setc(*cell); am=min(am0,math.sqrt((m-1)*z)*(1+1e-9)); T,neg=ve.T_of(P,r.ca)
    if ve.rhs(r,P,A,g,a,b,y,z,em)<0: return False
    if mode>0 and ve.quad(ve.core(r,A,eta,g,wc,h),T,neg,am,400000)[1] is not None: return False
    tf=ve.tailf(r,A,eta,g,wc if mode>0 else 0.,w,.3 if mode>0 else .2 if mode==0 else .1,th,p1); return tf is None or ve.quad(tf,T,neg,am,20000,2)[1] is None
jobs=[(tuple(v['cell'])+('ver',),lambda v=v:quad1(v['par'],v['P'],v['cell'],v['mode'],v['am'])) for v in L('ver') if v['ok']]
def mu1(x):
    a,b,y,z=x['cell']; setc(a,b,y,z); ct=x['cert']; k=ct.get('kind')
    if k=='row': return rowcert.check(r,c,ct,a,b,y,z,em)[0]
    if k=='theta': return any(quad1(ct['par']+[0.],ct['P'],x['cell'],md,None) for md in (-1,0))
    return mucert.check(r,c,ct,a,b,y,z,em)[0]
for f in ('mu','mus'): jobs+=[(tuple(x['cell'])+(f,),lambda x=x:mu1(x)) for x in (L(f) or dict(done=[]))['done']]
l=L('loc2')
def loc1(x): c.setV(1,l['V1']); h=r.caps(c,l['V1'])[0]; return local2.certify(c,r,x[0],x[1],x[2],x[3],x[4],h,em)[0]
jobs+=[((1.,l['V1'],x[0],x[1],'loc'),lambda x=x:loc1(x)) for x in l['done']]
for key,f in jobs:
    if key in have or time.time()-T0>sec: continue
    st['ok' if f() else 'bad'].append(key)
json.dump(st,open(fo,'w')); print((m,n),'rechecked ok',len(st['ok']),'of',len(jobs),'bad',st['bad'][:5])
