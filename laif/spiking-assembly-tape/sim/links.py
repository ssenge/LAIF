"""Worst case over all sequences of pushes and pops: how many links can one set get before it is renewed?
State: depth of the set after operation t (top = 1). Renewal at t covers depth <= d(t); depth d(t)+1 gets one link."""
v = lambda t: (t & -t).bit_length()-1
def worst(d, N, cap):
    best, S = 0, {}                         # S: depth -> most links so far of a set that is still alive
    for t in range(1, N+1):
        new = {}
        for x, l in S.items():
            for y in (x-1, x+1):
                if y > d(t): new[y] = max(new.get(y, 0), l + (y == d(t)+1))
        S = {y: l for y, l in new.items() if y <= cap}
        best = max([best, *S.values()])
        S = {**{y: 0 for y in range(1, d(t)+1)}, **S} if d(t) < cap else {y: 0 for y in range(1, cap+1)}
        for y in range(2, min(d(t), cap)+1): S[y] = max(S[y], 1)   # the cell above was pushed on it in the same renewal
        best = max(best, 1)
    return best
for N in (2**6, 2**9, 2**12): print(N, 'v+1:', worst(lambda t: v(t)+1, N, 200), ' 4*2^v:', worst(lambda t: 4*2**v(t), N, 1000), flush=True)
assert worst(lambda t: 4*2**v(t), 2**12, 1000) <= 2
