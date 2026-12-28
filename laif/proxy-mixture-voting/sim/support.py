# Exact example: every candidate in the support of EVERY maximal lottery is mixture-bad. Candidates a_0..a_(n-1), b_0..b_(n-1); c slightly above 1/(2n):
# D(a_s,a_t) = D(b_s,b_t) = 1/2, D(b_s,a_t) = 1/2+c (s != t), D(b_s,a_s) = c, so D(a_s,b_s) = 1-c. The cut {b_s} of the pair (b_s,a_s) has mu = 1-c and r_k <= 1/2+c for every k. usage: support.py
from fractions import Fraction as F
for n in (3, 5, 8, 12, 16):
    c = F(1, 2*n)+F(1, 1000*n); H = F(1, 2); m = 2*n; D = [[F(0) if x == y else H for y in range(m)] for x in range(m)]
    for s in range(n):
        for t in range(n): D[n+s][t] = c if s == t else H+c; D[t][n+s] = 1-D[n+s][t]
    assert all(D[x][z] <= D[x][y]+D[y][z] for x in range(m) for y in range(m) for z in range(m) if x != z)
    # uniform lottery p on the a's: sum_t p_t D(x,a_t) (own place counted 1/2) is 1/2 for a's and > 1/2 for b's, so p is maximal and no maximal lottery gives weight to a b;
    assert all(sum(D[n+s][t] for t in range(n))/n > H for s in range(n))
    # a maximal q on the a's needs 1/2+c - q_s/2 >= 1/2, so q_s <= 2c < 1/(n-1): all n weights are positive
    assert 2*c*(n-1) < 1
    l = min(D[s][n+s]/max(D[n+s]) for s in range(n)); assert l == (1-c)/(H+c); print('m', m, 'every supported candidate needs lambda >= %.4f' % l)
