# critical parameter of the path rule and of the full rule for a stored matrix (exact fractions). usage: full_crit.py file.json [more files]
import json,sys
from fractions import Fraction as F
def load(f):
    c=json.load(open(f))
    if isinstance(c,list): return [[F(x).limit_denominator(10**9) for x in r] for r in c]      # floating matrix D(a,b)=w_ba
    m=c['m']
    if 'profile' in c:
        n=sum(k for k,_ in c['profile']); w=[[0]*m for _ in range(m)]
        for k,rk in c['profile']:
            for x in range(m):
                for y in range(x+1,m): w[rk[x]][rk[y]]+=k
        return [[F(w[b][a],n) for b in range(m)] for a in range(m)]
    P,D=c['P'],c['D']; w=[[c['w'][a%P][(b-(a-a%P))%m] for b in range(m)] for a in range(m)]
    return [[F(w[b][a],D) if a!=b else F(0) for b in range(m)] for a in range(m)]
def pair(D,i,j,full):      # least lam for which (i,j) is not bad: min over k of max(admissible, bottleneck value of a path j->{i,k})
    m=len(D); best=None
    for k in range(m):
        if k==j: continue
        adm=F(1) if k==i else (D[j][i]/D[i][k] if D[i][k]>0 else None)
        if adm is None or best is not None and adm>=best: continue
        row=[max(D[k][b],D[i][b]) if full else D[k][b] for b in range(m)]; goal={i,k} if full else {k}
        d={j:F(0)}; done=set()
        while True:                # minimax path, arc a->b costs D(j,b)/row(a)
            a=min((x for x in d if x not in done),key=d.get,default=None)
            if a is None: v=None; break
            if a in goal: v=d[a]; break
            done.add(a)
            if row[a]>0:
                for b in range(m):
                    if b not in done:
                        c=max(d[a],D[j][b]/row[a])
                        if b not in d or c<d[b]: d[b]=c
        if v is None: continue
        v=max(v,adm)
        if best is None or v<best: best=v
    return best
def crit(D,full):
    m=len(D); return min(max(pair(D,i,j,full) or F(99) for i in range(m) if i!=j) for j in range(m))
if __name__=='__main__':
    for f in sys.argv[1:]:
        D=load(f); a,b=crit(D,False),crit(D,True); print(f.split('/')[-1],len(D),'path %.6f full %.6f'%(a,b))
