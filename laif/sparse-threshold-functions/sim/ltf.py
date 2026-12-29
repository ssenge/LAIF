import itertools, functools
@functools.lru_cache(None)
def ltfs(n, W=5):
    """All threshold functions on {0,1}^n as bitmasks (bit x = value at x)."""
    canon=set()
    for w in itertools.combinations_with_replacement(range(W+1),n):
        v=[sum(w[i] for i in range(n) if x>>i&1) for x in range(1<<n)]
        for t in set(v)|{max(v)+1}:
            canon.add(sum(1<<x for x in range(1<<n) if v[x]>=t))
    out=set()
    for p in itertools.permutations(range(n)):
        img=[sum((x>>i&1)<<p[i] for i in range(n)) for x in range(1<<n)]
        cp={sum(1<<img[x] for x in range(1<<n) if f>>x&1) for f in canon}
        for s in range(1<<n):
            out|={xorshift(f,s,n) for f in cp}
    assert len(out)=={1:4,2:14,3:104,4:1882,5:94572}[n],len(out)
    return out
def xorshift(f,s,n):
    for i in range(n):
        if s>>i&1:
            lo=sum(1<<x for x in range(1<<n) if not x>>i&1)
            f=((f&lo)<<(1<<i))|((f>>(1<<i))&lo)
    return f
