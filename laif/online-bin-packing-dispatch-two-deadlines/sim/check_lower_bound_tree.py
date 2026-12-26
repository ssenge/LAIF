from fractions import Fraction as F
import sys
eps,d=F(1,1000),F(1,100); u=(1-d)/14
def opt(items):
    it=sorted(items,reverse=True); best=[len(it)]
    vol=lambda T:sum(s for s,t in it if t in T)
    ce=lambda x:-(-x.numerator//x.denominator)
    lb=max(ce(vol('ELP')),ce(vol('E'))+ce(vol('P')))
    def rec(i,b):
        if len(b)>=best[0] or best[0]==lb: return
        if i==len(it): best[0]=len(b); return
        s,t=it[i]; seen=set()
        for j in range(len(b)):
            l,ty=b[j]
            if l+s<=1 and not(t=='E' and 'P' in ty) and not(t=='P' and 'E' in ty) and b[j] not in seen:
                seen.add(b[j]); n=(l+s,ty if t in ty else ''.join(sorted(ty+t))); rec(i+1,b[:j]+[n]+b[j+1:])
        rec(i+1,b+[(s,t)])
    rec(0,[]); return best[0]
leaves=[]
# state: open bins (load, hasE, tuple units), closed count, items, phase; adversary decides from history of ALG
def adv(p2bins,h):  # h: units released in phase 2; p2bins: unit loads
    if len(h)<11: return 1
    if len(h)<13: return 4
    if len(h)==13: return 7 if len(p2bins)==2 else 1
    return 8 if h[13]==7 else 11
def go(bins,closed,items,h):
    alg=closed+len(bins); o=opt(items) if items else 0
    if items and F(alg,o)>=F(7,4): leaves.append((alg,o,len(items),h)); return
    k=len(items)
    if k==3 and closed==0:
        closed=sum(e for _,e in bins); bins=[b for b in bins if not b[1]]; 
    if k<3: s,t=[(eps,'E'),(d,'L'),(1-eps,'E')][k]; nh=h
    else:
        if len(h)>=16: print("NO WIN",alg,o,h); sys.exit(1)
        x=adv(bins,h); s,t=x*u,'P'; nh=h+(x,)
    for i,(l,e) in enumerate(bins):
        if l+s<=1: go(bins[:i]+[(l+s,e or t=='E')]+bins[i+1:],closed,items+[(s,t)],nh)
    go(bins+[(s,t=='E')],closed,items+[(s,t)],nh)
go([],0,[],())
for l in leaves: print(l)
print(len(leaves),min(F(a,b) for a,b,*_ in leaves))
print('FF ex OPT',opt([(F(x,300),t) for x,t in [(60,'E'),(145,'L'),(120,'E'),(96,'L'),(120,'E'),(59,'P')]]))
for c in (4,2):
    r=[(F(min(2*n-1, (17*n+10*c)//10 if c==4 else (17*n+20-1)//10),n),n) for n in range(1,400)]; print('add',c,max(r))
