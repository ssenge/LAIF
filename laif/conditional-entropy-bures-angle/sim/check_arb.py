"""Rigorous enclosures with Arb (python-flint, 200 bits) for the numbers in PROOF.md: the states for d = 2,...,6, the d = 7 mixture and the threshold 46/47.
The states are built as full matrices; L = log rho_AB - log(1 x rho_B) is a matrix and V = Tr rho L^2 - (Tr rho L)^2. Runs in a few seconds."""
from fractions import Fraction as Q
from flint import arb, arb_mat, ctx
ctx.prec = 200
def A(q):
    q = Q(q); return arb(q.numerator) / arb(q.denominator)
def root(D):
    """encloses the root delta > 1 of e^(2x)(x-1)/(x+1) = D-1 (the left side increases)"""
    f = lambda x: (2 * A(x)).exp() * A(x - 1) / A(x + 1) - (D - 1)
    lo, hi = Q(1), Q(10)
    for _ in range(100):
        m = (lo + hi) / 2
        if f(m) < 0: lo = m
        elif f(m) > 0: hi = m
        else: break
    return A(lo).union(A(hi))
def g(D):
    x = root(D); return arb(D).log() + 1 + ((x + 1) / (2 * x)).log() - x - (x * x - 1).sqrt()
def tr(X, Y): return sum((X[i, j] * Y[j, i] for i in range(X.nrows()) for j in range(X.ncols())), arb(0))
def variance(d, n, pairs, l4):
    """rho = sum of l |v><v| over pairs (l, v) + l4 (projector on the rest of A x span(|1>..|d-1>)); vectors are dicts {(a, b): entry}."""
    N = d * n; ix = lambda a, b: a * n + b; log = lambda q: A(q).log()
    rest = {(a, b): arb(1) for a in range(d) for b in range(1, d)}
    R = [[arb(0)] * N for _ in range(N)]; G = [[arb(0)] * N for _ in range(N)]; I = [[arb(0)] * N for _ in range(N)]
    phi = {(j, j): 1 / arb(d - 1).sqrt() for j in range(1, d)}
    items = [(l, v) for l, v in pairs]
    for a, b in rest: k = ix(a, b); R[k][k] += A(l4); G[k][k] += log(l4); I[k][k] += 1
    def add(l, lg, v, one):
        for p, x in v.items():
            for q, y in v.items():
                i, j = ix(*p), ix(*q); R[i][j] += l * x * y; G[i][j] += lg * x * y; I[i][j] += one * x * y
    add(-A(l4), -log(l4), phi, -1)
    for l, v in items: add(A(l), log(l), v, 1)
    for i in range(N):                                                      # the eigenvectors resolve the identity
        for j in range(N): assert (I[i][j] - (i == j)).contains(0) and I[i][j].rad() < 1e-40
    B = [[sum((R[ix(a, i)][ix(a, j)] for a in range(d)), arb(0)) for j in range(n)] for i in range(n)]
    x = n - 1                                                               # with n = d+1 the last label is the extra one
    K = [[arb(0)] * n for _ in range(n)]
    for i in range(1, d): K[i][i] = B[i][i].log()
    for i in range(n):
        for j in range(n):
            if i != j and {i, j} != {0, d}: assert B[i][j].contains(0) and B[i][j].rad() < 1e-40    # zero by the structure of the state
    if n == d: K[0][0] = B[0][0].log()
    else:                                                                   # logarithm of the 2 x 2 block on |0>, |x>
        m, h, o = (B[0][0] + B[x][x]) / 2, (B[0][0] - B[x][x]) / 2, B[0][x]; r = (h * h + o * o).sqrt()
        s, t = ((m + r).log() + (m - r).log()) / 2, ((m + r).log() - (m - r).log()) / (2 * r)
        K[0][0], K[x][x], K[0][x], K[x][0] = s + t * h, s - t * h, t * o, t * o
    L = [[G[i][j] - (K[i % n][j % n] if i // n == j // n else 0) for j in range(N)] for i in range(N)]
    R, L = arb_mat(R), arb_mat(L); T = R * L; m = sum((T[i, i] for i in range(N)), arb(0))
    assert (sum((R[i, i] for i in range(N)), arb(0)) - 1).contains(0)
    return tr(T, L) - m * m
def small(d, l1, l2, l3, q):
    l4 = (1 - l1 - l3 - (d - 1) * l2) / (d * (d - 1) - 1); c, s = A(q).sqrt(), A(1 - q).sqrt(); f = 1 / arb(d - 1).sqrt()
    u1 = {(0, 0): c, **{(j, j): s * f for j in range(1, d)}}; u3 = {(0, 0): -s, **{(j, j): c * f for j in range(1, d)}}
    return variance(d, d, [(l1, u1), (l3, u3)] + [(l2, {(j, 0): arb(1)}) for j in range(1, d)], l4)
def large(d, l1, l3, l5, l2, m2, T):
    l4 = (1 - l1 - l3 - l5 - (d - 1) * (l2 + m2)) / (d * (d - 1) - 1); assert l4 > 0
    (a, b), (c, s), (e, f), (p, q) = [((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)) for t in T]
    mul = lambda X, Y: [[sum(X[i][k] * Y[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    R = mul(mul([[a, b, 0], [-b, a, 0], [0, 0, 1]], [[c, 0, s], [0, 1, 0], [-s, 0, c]]), [[1, 0, 0], [0, e, f], [0, -f, e]])
    w = 1 / arb(d - 1).sqrt()
    V = [(l, {(0, 0): A(r[0]), (0, d): A(r[1]), **{(j, j): A(r[2]) * w for j in range(1, d)}}) for l, r in zip((l1, l3, l5), R)]
    for j in range(1, d): V += [(l2, {(j, 0): A(p), (j, d): A(q)}), (m2, {(j, 0): A(-q), (j, d): A(p)})]
    return variance(d, d + 1, V, l4)
def show(name, v, bound):
    assert v > bound; print(name, "V =", v.str(12), " >  isotropic maximum", bound.str(12))
if __name__ == "__main__":
    iso = lambda d: root(d * d) ** 2 - 1; D6, D4 = 10 ** 6, 10 ** 4
    show("d=2", small(2, Q("0.885"), Q("0.0885"), Q("0.0165"), Q("0.81")), iso(2))
    show("d=3", small(3, Q("0.815"), Q("0.0614"), Q("0.019"), Q("0.64")), iso(3))
    show("d=4", small(4, Q("0.768"), Q("0.04"), Q("0.0204"), Q("0.467")), iso(4))
    show("d=5", large(5, *[Q(x, D6) for x in (727822, 157, 18763, 34189, 164)], [Q(x, D4) for x in (2981, -4701, -1771, -73137)]), iso(5))
    show("d=6", large(6, *[Q(x, D6) for x in (16318, 709277, 180, 24716, 182)], [Q(x, D4) for x in (2843, -139, 8881, 485)]), iso(6))
    w, r = Q("0.9915"), Q("0.713"); law = [(w * r, 7 * r), (w * (1 - r), 7 * (1 - r) / 48), (1 - w, Q(1, 7))]
    m = sum(A(p) * A(x).log() for p, x in law); show("d=7", sum(A(p) * A(x).log() ** 2 for p, x in law) - m * m, iso(7))
    assert g(46) < 0 < g(47); print("threshold: g(46) =", g(46).str(8), " g(47) =", g(47).str(8))
