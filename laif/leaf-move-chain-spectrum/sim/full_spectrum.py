"""Full spectrum of the labelled leaf-move chain, n = 4..7, against PROOF.md Theorem 2 (integer arithmetic for the prediction).

n(2n-5) P has eigenvalue n(2n-5) once, and n(n-4) - m(m-4) + 2(diag(la) - diag(nu)) with multiplicity k_nu * f^la
for 4 <= m <= n, nu |- m, la/nu a horizontal strip of size n-m, where k_nu = multiplicity of nu in the kernel module K_m,
found from ch V_n = h_n + sum_m ch K_m h_{n-m}. V_n is decomposed with characters (fixed points of permutations on trees).
"""
from collections import Counter
from math import factorial
import numpy as np
from small_cases import all_labelled, canon, remove, insert, edges, partitions, dim


def character(la, mu):
    """Murnaghan-Nakayama through beta numbers."""
    if not mu:
        return 1
    k, L = mu[0], len(la)
    beta = [la[i] + L-1-i for i in range(L)]
    s = 0
    for i, b in enumerate(beta):
        c = b-k
        if c >= 0 and c not in beta:
            sign = (-1)**sum(1 for x in beta if c < x < b)
            nb = sorted(beta[:i]+[c]+beta[i+1:], reverse=True)
            s += sign*character(tuple(nb[j]-(L-1-j) for j in range(L)), mu[1:])
    return s


def fixed_points(trees, n, mu):
    perm, i = {}, 0
    for k in mu:
        for j in range(k):
            perm[i+j] = i+(j+1) % k
        i += k
    count = 0
    for A in trees:
        B = {perm.get(v, v): [perm.get(w, w) for w in ws] for v, ws in A.items()}
        count += canon(A, True) == canon(B, True)
    return count


def zsize(mu):
    z = 1
    for k, c in Counter(mu).items():
        z *= k**c * factorial(c)
    return z


def content_sum(la):
    return sum(j-i for i, r in enumerate(la) for j in range(r))


def strips(nu, k):
    """All la with la/nu a horizontal strip of size k."""
    rows = list(nu)+[0]
    def rec(i, left):
        if i == len(rows):
            if left == 0:
                yield ()
            return
        cap = left if i == 0 else min(left, rows[i-1]-rows[i])
        for a in range(cap+1):
            for rest in rec(i+1, left-a):
                yield (rows[i]+a,)+rest
    for la in rec(0, k):
        yield tuple(x for x in la if x)


K = {}
for n in range(4, 8):
    trees = all_labelled(n)
    chi = {mu: fixed_points(trees, n, mu) for mu in partitions(n)}
    V = {}
    for la in partitions(n):
        num = sum(factorial(n)//zsize(mu)*chi[mu]*character(la, mu) for mu in chi)
        assert num % factorial(n) == 0
        V[la] = num//factorial(n)
    assert sum(V[la]*dim(la) for la in V) == len(trees)
    ker = Counter(V)
    ker[(n,)] -= 1
    pred = Counter({n*(2*n-5): 1})
    for m in range(4, n):
        for nu, k in K[m].items():
            for la in strips(nu, n-m):
                ker[la] -= k
                pred[n*(n-4)-m*(m-4)+2*(content_sum(la)-content_sum(nu))] += k*dim(la)
    assert min(ker.values()) >= 0
    K[n] = {la: k for la, k in ker.items() if k}
    pred[0] += sum(k*dim(la) for la, k in K[n].items())
    idx = {canon(A, True): i for i, A in enumerate(trees)}
    B = np.zeros((len(trees),)*2)
    for i, A in enumerate(trees):
        for l in range(n):
            R = remove(A, l)
            for e in edges(R):
                B[i, idx[canon(insert(R, l, e), True)]] += 1
    ev = np.linalg.eigvalsh(B)
    got = Counter(int(round(x)) for x in ev)
    assert abs(ev-np.round(ev)).max() < 1e-8
    assert got == +pred, (n, got, pred)
    gap = n*(2*n-5) - sorted(set(got))[-2]
    assert gap == min(42, 2*n+15, 4*n-4)
    print('n =', n, 'K_n =', K[n], '\n   eigenvalues of n(2n-5)P with multiplicity:', dict(sorted(got.items(), reverse=True)))
