"""Step lemma of Theorem D (m = 5). Usage: five.py 5 START K with START = star, pp (signs +,+) or pm (signs +,-).
Cases needed: star 1, star 2, star 3, star 4, pp 2, pp 3, pm 2. "unsat" means that the lemma holds for all real parameters.
S = all box vectors of {b + s1 e e_i + s2 f e_j : i in C1, j in C2}, all of them reached. Targets: a new undecided item for one star, or T fixed and a
sub-product A x B in which every box vector of the new product has its predecessor in S. Each added clause says that one concrete target is not full with (P);
the clauses are valid for all parameters, so "unsat" for the hypotheses with these clauses proves the lemma."""
import sys, os, time
from z3 import *
from itertools import combinations
from fractions import Fraction as Fr
m=int(sys.argv[1]); st=sys.argv[2]; k=int(sys.argv[3]); fl=sys.argv[4:]; M=range(m); t0=time.time()
RS=[R for r in range(1,m) for R in combinations(M,r)]; Q=range(len(RS)); s2=-1 if st=='pm' else 1; two=st!='star'
a=[Real(f'a{i}') for i in M]; b=[Real(f'b{i}') for i in M]; d,e,f=Reals('d e f'); c1=[Bool(f'p{i}') for i in M]; c2=[Bool(f'q{i}') for i in M]
S=SolverFor('QF_LRA'); S.add(d>0,d<=1,e>0,e<=1,*[And(0<=t,t<=d) for t in a]); S.add(Sum(a)==k*d)
S.add(*([f>0,f<=1,Sum(b)==-e-s2*f] if two else [Sum(b)==-e]))
su=lambda s,R: Sum([s[i] for i in R]) if len(R)>1 else s[R[0]]; bx=lambda s: And([And(t<=1,t>=-1) for t in s])
J=list(M) if two else [None]; X={}; vec={}
for i in M:
    for j in J:
        vec[i,j]=[b[r]+(e if r==i else 0)+(s2*f if (two and r==j) else 0) for r in M]; X[i,j]=And(c1[i],c2[j],bx(vec[i,j])) if two else c1[i]
if not two: S.add(*[Implies(X[ij],bx(vec[ij])) for ij in X])
okm={}                                                     # (P) of the start
for ij in X:
    for q in Q: okm[ij,q]=Bool(f'o{ij[0]}_{ij[1]}_{q}'); S.add(okm[ij,q]==And(X[ij],su(vec[ij],RS[q])>=-1))
for q in Q: S.add(Or([okm[ij,q] for ij in X]))
swaps=[[(i,j),(j,i)] for i,j in combinations(M,2)] if st=='pp' else ([[(i,i) for i in M]] if st=='pm' else [])
if two and 'all' not in fl:
    for g in [[(i,j) for i in M] for j in M]+[[(i,j) for j in M] for i in M]+swaps: S.add(Or([And([Not(okm[x,q]) for x in g]) for q in Q]))
for x in fl:
    if x!='union' and ('=' in x or '<' in x or '>' in x): S.add(eval(x))
assert S.check()==sat
memo={}
def atom(ij,T):                                             # successor present; bad-for-R literals (one-sided definitions, created on demand)
    if (ij,T) not in memo:
        v=[vec[ij][r]-a[r]+(d if r in T else 0) for r in M]; n=len(memo); Y=Bool(f'y{n}'); S.add(Implies(And(X[ij],bx(v)),Y)); L=[]
        for q in Q: z=Bool(f'z{n}_{q}'); S.add(Implies(z,Or(Not(Y),su(v,RS[q])<-1))); L.append(z)
        memo[ij,T]=(Y,L)
    return memo[ij,T]
Ts=list(combinations(M,k)); news=[[tuple(sorted(U+(x,))) for x in M if x not in U] for U in combinations(M,k-1)]+[[tuple(y for y in V if y!=x) for x in V] for V in combinations(M,k+1)]
NB={}
def newbox(ij,T):                                      # one-sided: literal true => product cell (i,j) allowed, vector in the box after T, predecessor NOT in S
    if (ij,T) not in NB:
        v=[vec[ij][r]-a[r]+(d if r in T else 0) for r in M]; w=Bool(f'nb{len(NB)}'); S.add(Implies(w,And(bx(v),Not(bx(vec[ij]))))); NB[ij,T]=w
    return NB[ij,T]
grids=[]                                                    # (rows, cols, cell) with cell -> (ij,T)
if two: grids+=[(list(M),N,lambda i,T,j=j:((i,j),T)) for j in M for N in news]+[(list(M),N,lambda j,T,i=i:((i,j),T)) for i in M for N in news]
else: grids+=[(list(M),N,lambda i,T:((i,None),T)) for N in news]
if 'noswap' not in fl: grids+=[(g,N,lambda ij,T:(ij,T)) for g in swaps for N in news]
subs=lambda L: [c for r in range(1,len(L)+1) for c in combinations(L,r)]
def val(mo,t): t=mo.eval(t,model_completion=True); return Fr(t.numerator_as_long(),t.denominator_as_long())
if 'union' in fl: grids.append((list(X),Ts,lambda ij,T:(ij,T)))
it=0
while True:
    r=S.check(); it+=1
    if r!=sat or time.time()-t0>280: print(m,st,k,*fl,r if r!=sat else 'UNDECIDED (time)','clauses',it-1,round(time.time()-t0),flush=True); break
    mo=S.model(); A_=[val(mo,t) for t in a]; Bv=[val(mo,t) for t in b]; dv,ev=val(mo,d),val(mo,e); fv=val(mo,f) if two else Fr(0)
    pres={ij for ij in X if is_true(mo.eval(X[ij],model_completion=True))}; good={}
    for i,j in pres:
        for T in Ts:
            v=[Bv[r]+(ev if r==i else 0)+(s2*fv if r==j else 0)-A_[r]+(dv if r in T else 0) for r in M]
            if max(map(abs,v))<=1: good[(i,j),T]=sum(1<<q for q in Q if sum(v[x] for x in RS[q])>=-1)
    full=(1<<len(RS))-1; found=[]
    for rows,cols,cell in grids:
        g=[cell(x,y) for x in rows for y in cols]; u=0
        for c in g: u|=good.get(c,0)
        if u==full: found.append((0,[c for c in g if c[0] in X],[]))
    if two:
        R1=[i for i in M if is_true(mo.eval(c1[i],model_completion=True))]; R2=[j for j in M if is_true(mo.eval(c2[j],model_completion=True))]
        for T in Ts:
            for A in subs(R1):
                for B2 in subs(R2):
                    u=0; ok=True
                    for i in A:
                        for j in B2:
                            u|=good.get(((i,j),T),0)
                            if (i,j) not in pres:
                                v=[Bv[r]+(ev if r==i else 0)+(s2*fv if r==j else 0)-A_[r]+(dv if r in T else 0) for r in M]
                                if max(map(abs,v))<=1: ok=False
                    if ok and u==full: found.append((len(A)*len(B2),[((i,j),T) for i in A for j in B2],[((i,j),T) for i in A for j in B2]+[(A,B2)]))
    if not found:
        print(m,st,k,*fl,'SAT clauses',it-1,round(time.time()-t0)); print('  d',dv,'e',ev,'f',fv,'b',*Bv,'a',*A_,'E',sorted(pres,key=str)); break
    found.sort(key=lambda x:x[0])
    for _,g,one in found[:8]:
        ms=[atom(*x) for x in g]; cl=[And([L[q] for _,L in ms]) for q in Q]
        if one: A,B2=one[-1]; cl+=[newbox(*x) for x in one[:-1]]+[Not(c1[i]) for i in A]+[Not(c2[j]) for j in B2]
        S.add(Or(cl))
if r==unsat: open(f'ex_{m}_{st}_{k}{len(fl)}.smt2','w').write('(set-logic QF_LRA)\n'+S.to_smt2())
