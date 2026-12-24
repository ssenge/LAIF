"""One stack in three areas, real dynamics: a pop fires the k-cap of the input from the set that fires now, errors included.
Push: new random k-set, linked to the set that fires. 'renew' pops v_2(t)+1 cells after operation t and pushes them again.
Stops when a popped set shares less than half of its neurons with the stored one."""
import numpy as np
p = .5
def run(n, k, mode, renew, b, ops, seed=1):
    r = np.random.default_rng(seed); g = 1+b*(2*np.log(n/k)*(1-p)/(p*k))**.5
    W = np.stack([(r.random((n, n), np.float32) < p).astype(np.float32) for _ in range(3)])  # W[i]: edges from area i to i+1
    st = [r.choice(n, k, False)]; into = [0]; cur = st[0]; links = most = 0; low = 1.
    def push():
        nonlocal links, cur, most
        A = r.choice(n, k, False); W[-len(st) % 3][np.ix_(A, cur)] *= g; into[-1] += 1; most = max(most, into[-1])
        st.append(A); into.append(0); cur = A; links += 1
    def pop():
        nonlocal cur, low
        st.pop(); into.pop(); v = W[-len(st) % 3][cur].sum(0); cur = np.argpartition(-v, k)[:k]
        low = min(low, np.isin(cur, st[-1]).mean()); return low >= .5
    for _ in range(20): push()
    for t in range(1, ops+1):
        ok = True
        if (t % 2 if mode == 'to and fro' else r.random() < .5): push()
        elif len(st) > 1: ok = pop()
        d = min((t & -t).bit_length(), len(st)-1) if renew else 0
        for _ in range(d): ok = ok and pop()
        if not ok: return t, links, most, low
        for _ in range(d): push()
    return None, links, most, low
if __name__ == '__main__':
    n, k = 10000, 100; u = (n/k)**2
    for b in (3, 5):
        for mode in ('to and fro', 'random'):
            for renew in (0, 1):
                t, l, m, low = run(n, k, mode, renew, b, int(u/2))
                print(f'n={n} k={k} b={b} {mode:10} renew={renew}: lost at {t}, links {l} = {l/u:.3f}(n/k)^2 = {l*k/n:.1f} n/k, most links to one set {m}, lowest overlap {low:.2f}', flush=True)
