def strong(out):
    n=len(out)
    def r(o):
        s={0};q=[0]
        while q:
            for w in o[q.pop()]:
                if w not in s: s.add(w);q.append(w)
        return len(s)==n
    inn=[{u for u in range(n) if w in out[u]} for w in range(n)]
    return r(out) and r(inn)
def step(s,out,d):
    z=list(s)
    for u in range(len(s)):
        if s[u]>=d[u]:
            z[u]-=d[u]
            for w in out[u]: z[w]+=1
    return tuple(z)
def period(s,out,cap=10**6):
    d=[len(o) for o in out];seen={};t=0
    while s not in seen: seen[s]=t;t+=1;s=step(s,out,d); assert t<cap
    return t-seen[s]
