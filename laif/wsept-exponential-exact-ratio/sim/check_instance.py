"""Exact finite instances (N small jobs, k large jobs, all w_j = a_j), independent of the theory: list cost / cost of 'large first'."""
import sys
def cost(m, k, a, N, big_first):
    e = m/N; prev = None                                   # prev[j] = V(i-1, j): i small and j large jobs unfinished
    for i in range(N + 1):
        cur = [0.0]*(k + 1)
        for j in range(k + 1):
            if i + j == 0: continue
            if big_first: B = min(j, m); s = min(i, m - B)
            else: s = min(i, m); B = min(j, m - s)
            cur[j] = (i*e + j*a + (s/e*prev[j] if s else 0) + (B/a*cur[j-1] if B else 0))/(s/e + B/a)
        prev = cur
    return prev[k]
if __name__ == "__main__":
    for m, k, a, N in ((2, 1, 1.976, 20000), (4, 2, 1.8405, 20000), (40, 18, 1.78, 40000), (200, 90, 1.7726, 1000000)):
        r = cost(m, k, a, N, False)/cost(m, k, a, N, True); print(m, k, a, N, "ratio", round(r, 6), flush=True)
    assert 1.2436 < r < 1.2442203
