# independent exact DP (python ints, dict of states) for the certificate P=10,N=80,K=124,L=22: units 1/12800
P,N,K,L=10,80,124,22; q=16*P*N
D=[(q//8,-7*q//8,0),(q//8*(P-1)//P,-7*q//8*(P-1)//P,0)]*L
S=[((q-q//N)//2,0,0)]+D
for k in range(K): S+=[(q-q//N,0,(q//N if k%2 else -q//N))]+D
assert all(sum(map(abs,v))<=q for v in S)
def alive(B):
    R={(0,0,0)}
    for i,v in enumerate(S):
        R={p for r in R for e in (1,-1) for p in [tuple(a+e*b for a,b in zip(r,v))] if max(map(abs,p))<=B}
        if not R: return i+1
    return 0
print('vectors',len(S),D[:2],S[0],S[45],S[90]); print('box 19279: dies at step',alive(19279),'| box 19280: dies at step',alive(19280),'(0 = a signing exists)')
