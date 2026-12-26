import random
exec(open('filt.py').read().split("for m in range(4")[0])
random.seed(3)
for trial in range(3000):
    m=random.randrange(4,14); N=random.randrange(1,6); r=random.choice([m-2,m,2*m])
    P=tuple([0,0]+list(range(1,m-1)))
    assert aperiodic(P)
    ys=[[random.randrange(r) if random.random()<.5 else random.randrange(min(r,3)) for _ in range(m-2)] for _ in range(N)]
    if random.random()<.5:
        k=random.randrange(N); ys[k]=random.sample(range(r),m-2) if r>=m-2 else ys[k]
    # block k: marker q_k=1000+k twice, then y (alphabet 0..r-1); P-window at block start matches iff y distinct
    T=[]
    for k in range(N): T+= [1000+k,1000+k]+ys[k]
    extra=random.randrange(0,3*m)
    i=0
    while len(T)<N*m+extra: T+=[2000+i,2000+i]; i+=1
    A=len(T)-m+1
    got=[a for a in range(A) if canon(P)==canon(tuple(T[a:a+m]))]
    exp=[k*m for k in range(N) if len(set(ys[k]))==m-2]
    assert got==exp,(P,T,got,exp)
print('ok')
