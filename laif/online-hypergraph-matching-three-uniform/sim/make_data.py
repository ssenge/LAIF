"""make_data.py in.npz out.json N : integer instance data (level list, price multiplicities, triple counts) from an LP solution."""
import sys,json,numpy as np
d=np.load(sys.argv[1]);N=int(sys.argv[3])
if "Ys" in d: Ys=[int(y) for y in d["Ys"]];Y=d["Y"];T=d["T"];f=N/int(d["Q"])
else: Q=int(sys.argv[1].split("_")[1].split(".")[0]);Ys=list(range(1,Q+1));Y=d["T"][:,0];T=d["T"][:,1:];f=N
q=np.floor(f*d["q"]+1e-6).astype(int)
top=int(T.max());K=np.zeros(top+2,int);lev={}
for y in Ys:
    k=(Y==y)&(q>0);lev[y]=[[int(a) for a in t]+[int(c)] for t,c in zip(T[k],q[k])]
    h=np.zeros(top+2,int)
    for a,b,c,m in lev[y]:
        for v in (a,b,c): h[v]+=m
    K=np.maximum(K,np.cumsum(h[::-1])[::-1])       # vertices needed with price >= v
mult={v:int(K[v]-K[v+1]) for v in range(1,top+1) if K[v]>K[v+1]}
json.dump(dict(levels=Ys,multiplicity=mult,triples=lev),open(sys.argv[2],"w"),separators=(",",":"))
S=sum(v*c for v,c in mult.items());print("S",S)
