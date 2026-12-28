# Exact example against every rule "j has the least sum over y of phi(D(j,y))", phi = max(0, x-a)^b (integers over N).
# Candidates: i, j, and Y = three groups of n clones; D = 1/2 inside a group, 2/3 and 1/3 between groups (cyclic), D(j,y) = 1/2, D(i,y) = 1/2+eps, D(j,i) = 1-eps.
# The cut U = {i} has mu = D(j,i) and every proxy k has r_k(U) <= max_y D(i,y), so the pair (i,j) needs lambda >= (1-eps)/(1/2+eps). usage: clones.py
from fractions import Fraction as F
def build(n, eps):
    m = 3*n+2; H = F(1, 2); D = [[H if a != b else F(0) for b in range(m)] for a in range(m)]; g = lambda y: (y-2)//n
    for a in range(2, m):
        for b in range(2, m):
            if (g(b)-g(a)) % 3 == 1: D[a][b] = F(2, 3); D[b][a] = F(1, 3)
        D[0][a] = H+eps; D[a][0] = H-eps
    D[1][0] = 1-eps; D[0][1] = eps
    assert all(D[a][b]+D[b][a] == 1 for a in range(m) for b in range(m) if a != b) and all(D[a][c] <= D[a][b]+D[b][c] for a in range(m) for b in range(m) for c in range(m) if a != c)
    return D
def need(D): return D[1][0]/max(D[0])             # lower bound for lambda from the cut {i}: r_k = D(i,k) or max_y D(i,y)
def smallest(a, b, eps, top=400):                 # least n for which j is the only minimiser; the rows of one group are equal up to order
    for n in range(1, top):
        f = lambda x: max(F(0), x-a)**b; S = {'i': 3*n*f(F(1, 2)+eps)+f(eps), 'j': 3*n*f(F(1, 2))+f(1-eps), 'y': n*(f(F(2, 3))+f(F(1, 3)))+(n-1)*f(F(1, 2))+f(F(1, 2)-eps)+f(F(1, 2))}
        if S['j'] < min(S['i'], S['y']): return n
if __name__ == '__main__':
    for a, b in ((F(1, 2), 2), (F(1, 2), 1), (F(2, 5), 2), (F(0), 2), (F(0), 4), (F(0), 8), (F(0), 16)):
        for eps in (F(1, 10), F(1, 20), F(1, 100)):
            n = smallest(a, b, eps, 3000)
            if n is None: print('a', a, 'b', b, 'eps', eps, 'no n below 3000'); continue
            l = (1-eps)/(F(1, 2)+eps); chk = ''
            if n <= 25: D = build(n, eps); assert need(D) == l; s = [sum(max(F(0), x-a)**b for t, x in enumerate(r) if t != q) for q, r in enumerate(D)]; assert min(s) == s[1] and s.count(s[1]) == 1; chk = 'full matrix checked'
            print('a', a, 'b', b, 'eps', eps, 'm', 3*n+2, 'lambda >= %.4f' % l, chk)
