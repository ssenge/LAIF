"""Theorem 2 against iso.py: for every n and every type la with at most c boxes below row 1 (c = n: all types).
k_nu is read off as the multiplicity of e = 0 at level |nu|; everything at level n > |nu| is then a prediction.
usage: compare.py nmax c [maxsize]"""
import sys
from iso import *
def cont(l): return sum(j-i for i,x in enumerate(l) for j in range(x))
def strip(l,v): v=v+(0,)*(len(l)-len(v)); return len(v)==len(l) and all(l[i]>=v[i]>=(l[i+1] if i+1<len(l) else 0) for i in range(len(l)))
def spectra(n,c,mx):
    top=n*(2*n-5); res={}
    for l in parts(n):
        if n-l[0]>c or len(states(l))>mx: continue
        if any(kostka(k,l) and k not in res and k!=l for k in parts(n)): continue
        w=top-spec(l); r=np.rint(w); assert abs(w-r).max()<1e-7
        x=Counter(int(v) for v in r)
        for k,m in res.items():
            K=kostka(k,l)
            for v,y in m.items():
                if K: x[v]-=K*y
        res[l]={v:y for v,y in x.items() if y}; assert all(y>0 for y in res[l].values())
    return res
if __name__=="__main__":
    nm,c=int(sys.argv[1]),int(sys.argv[2]); mx=int(sys.argv[3]) if len(sys.argv)>3 else 3200
    k={}
    for n in range(4,nm+1):
        top=n*(2*n-5); R=spectra(n,c,mx); bad=0; pairs=0
        for l,m in R.items():
            pred=Counter({0:1} if len(l)==1 else {})
            for v,kv in k.items():
                if kv and strip(l,v):
                    s=sum(v); e=n*(n-4)-s*(s-4)+2*(cont(l)-cont(v)); assert e>0 or not kv
                    pred[top-e]+=kv; pairs+=1
            k[l]=m.get(top,0)
            got={a:b for a,b in m.items() if a!=top}
            if got!={a:b for a,b in pred.items() if b and a!=top}: bad+=1; print("MISMATCH",n,l,got,dict(pred))
        print("n",n,"types",len(R),"of",len(list(parts(n))),"pairs with nu<la",pairs,"mismatches",bad,"trees covered",sum(nd(l)*sum(m.values()) for l,m in R.items()),"kernel dim covered",sum(nd(l)*k[l] for l in R),flush=True)
    print({v:x for v,x in k.items() if x and sum(v)<=8})
