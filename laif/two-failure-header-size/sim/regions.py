"""Scheme of Theorem B on layered networks built to have many regions; fixed seed and count."""
import sys, random
sys.dont_write_bytecode=True
import upper
r=random.Random(7); st={}; N=0; ns=[]
while N<600:
    c=r.randint(1,5); A=set(); k=1; y=0; lays=[]
    if r.random()<.4: lays.append([0]); A|={(0,1),(1,0)}; k=2; top=True
    else: lays.append([0]); top=False
    for _ in range(c):
        for _ in range(r.choice((1,1,2))): lays.append([k,k+1]); k+=2
        lays.append([k]); k+=1
    if r.random()<.5: lays.append([k,k+1]); k+=2; lays.append([k]); k+=1
    t=k-1
    for X,Y in zip(lays,lays[1:]):
        A|={(a,b) for a in X for b in Y if r.random()<.97}|{(b,a) for a in X for b in Y if r.random()<.15}
    A|={(a,b) for X in lays for a in X for b in X if a!=b and r.random()<.95}
    if top: A.add((1,lays[1][0]))
    if t not in upper.closure(upper.fwd(A),0): continue
    x=upper.run(A,0,t,r,'chain',st); assert x is None,x; N+=1; ns.append(k)
print(N,min(ns),max(ns),st)
