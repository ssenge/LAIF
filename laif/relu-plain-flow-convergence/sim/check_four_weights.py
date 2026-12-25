"""Integer certificates for four weights. Run with Python 3.9 or later."""
if not __debug__:
    raise RuntimeError("Enable assertions")
import time
from fractions import Fraction, Fraction as F
from itertools import permutations
from math import gcd
from base64 import b64decode
from zlib import decompress
from math import isqrt, comb, lcm
from functools import cache

S = 10**15


class I:
    """Closed interval [lo/S, hi/S]."""

    __slots__ = ("lo", "hi")

    def __init__(self, l, h):
        assert l <= h
        self.lo, self.hi = l, h

    def __add__(a, b):
        b = iv(b)
        return I(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return I(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-iv(b))

    def __rsub__(a, b):
        return iv(b) + (-a)

    def __mul__(a, b):
        b = iv(b)
        p = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return I(min(p) // S, -(-max(p) // S))

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = iv(b)
        assert b.lo > 0
        return a * I(S * S // b.hi, -(-S * S // b.lo))

    def pos(a):
        return I(max(a.lo, 0), max(a.hi, 0))

    def root(a):
        assert a.lo >= 0
        return I(isqrt(a.lo * S), isqrt(a.hi * S) + 1)


def iv(n):
    if isinstance(n, I):
        return n
    assert isinstance(n, int)
    return I(n * S, n * S)


def rat(a, b):
    assert b > 0
    return I(a * S // b, -(-a * S // b))


def box(i, n):
    return I(i * S // n, -(-(i + 1) * S // n))


def minimum(a, b):
    return I(min(a.lo, b.lo), min(a.hi, b.hi))


def m(a):
    return rat(a, 1000)


alpha = I(1570796326794896, 1570796326794897)
series = [rat(comb(2 * n, n), 4**n * (2 * n + 1)) for n in range(50)]


@cache
def endpoint(r):
    assert 0 <= r <= S
    x = I(r, r)
    if 2 * r <= S:
        # The tail in scaled Horner form before 50 steps is bounded by 2.
        U = I(0, 2 * S)
        for c in reversed(series):
            U = c + x * U
    else:
        U = (alpha - (1 - x).root() * endpoint(S - r)[0]) / x.root()
    J = (1 - x).root() + x * U - 1
    return U, J, x * U / 2 - J - x * x / 24


def data(x):
    # All three functions have nonnegative power series in x.
    return [I(a.lo, b.hi) for a, b in zip(endpoint(x.lo), endpoint(x.hi))]


def constants():
    # Bound pi/2 using 32 and 33 terms for each arctangent.
    denominators = [(2 * i + 1) * n ** (2 * i + 1) for n in (2, 3) for i in range(33)]
    den = lcm(*denominators)
    lo = 2 * sum(
        (-1) ** i * (den // d)
        for n in (0, 33)
        for i, d in enumerate(denominators[n : n + 32])
    )
    hi = lo + 2 * sum(den // denominators[j] for j in (32, 65))
    assert alpha.lo * den < lo * S <= hi * S < alpha.hi * den

def maximum(a,b):
    return -minimum(-a,-b)


start=time.monotonic()
constants()
a=m(500)
U,J,_=data(a)
assert (a*U/2-J).hi < (m(61)*a*a).lo
assert alpha.lo > m(1570).hi and alpha.hi < m(1571).lo
z=m(50)
assert ((iv(1)/(1-z).root()-data(z)[0])/(2*z)).hi<m(190).lo
x=rat(1,3)
assert ((m(571)*x-data(x)[1])/(x*(1-x))).hi<(m(150)*m(570)).lo


def split(x):
    a = (x.lo + x.hi) // 2
    return (I(x.lo, a), I(a, x.hi))



def mixed(t, b):
    # The zero endpoint of the linear bound holds by positivity.
    s = 1 - t
    st = [(I(0, t.hi), I(0, s.hi))]
    count = 0
    while st:
        X, Y = st.pop()
        M = (1 - X).root()
        N = (1 - Y).root()
        p = X * (1 - Y)
        q = Y * (1 - X)
        u = (1 - p).root()
        v = (1 - q).root()
        P = (iv(1) / M + iv(1) / u) / (2 * N * (1 + N) * (1 - X))
        Q = iv(1) / ((1 - Y * (1 + M) * (1 + M) / 4).root() * M * (1 + M) * (1 - Y))
        gap = t * s * (iv(1) / (2 * u * (1 + u)) + iv(1) / (2 * v * (1 + v)) - m(500)) + b * (t * (Q - m(500)) - s * (P - m(500)))
        count += 1
        if gap.lo >= -S // 500:
            continue
        if max(X.hi - X.lo, Y.hi - Y.lo) < S // 10000:
            return -1
        if X.hi - X.lo >= Y.hi - Y.lo:
            st.extend(((x, Y) for x in split(X)))
        else:
            st.extend(((X, y) for y in split(Y)))
    return count



def runmix():
    total = 0
    for j in range(25, 90):
        t = box(j, 100)
        U, J, _ = data(t)
        b = (J - (1 - t) / 6).pos() / (U + rat(1, 3))
        c = mixed(t, b)
        assert c > 0, (j, c)
        total += c
    print(total)

print('mixed', end=' ')
runmix()
lo, hi = (F('.5707'), F('.5708'))
n = F('.59') * F('.207')
for d, (p, z, w) in enumerate([('0.16', '.56', '.281'), ('.145', '.348', '.255'), ('.13', '.187', '.228'), ('.13', '.187', '.228'), ('.1135', '0', '.199')]):
    p, z, w = map(F, (p, z, w))
    L = 1 + d / hi
    assert p * (L + 1 / hi) >= 1 - z and p <= w * lo
    assert n * L + (n - F('.70') * F('.207')) / lo > F('.081')
    assert p * (4 + L / 2) - F('.5') >= F('.22')
    assert n * (4 + L / 2) - F('.342') * F('.207') > F('.47')
    assert p / hi - F('.038') * F('.65') > (z + F('.108')) / 3
assert n / hi - F('.038') * F('2.32') > F('.369') / 3
assert alpha.lo > rat(15707, 10000).hi and alpha.hi < rat(15708, 10000).lo
assert 8 * hi < F('4.57')
assert (hi - F('.5')) * 3 / 4 + (hi - F('.5')) ** 2 / 2 < F('.056')
assert F('.160') - F('.560') / 3 - F('.2') * F('.0594') > -F('.039')
assert F('.295') + F('.081') / 3 - 2 * F('.0594') > F('.203')
assert F('.075') > F('.925') * F('.081')
assert F('.039') + F('.075') * F('.65') < F('.925') * F('.096')
assert F('.203') > F('.075') * F('2.32')
assert F('.081') ** 2 / 2 + 3 * F('1.081') ** 2 / 64 > F('.056')
assert F('.22') > F('.081') * F('.096') + 6 * F('1.081') * F('.746') / 64
assert F('.47') > 6 * F('1.081') * F('2.32') / 64
assert F('.91') - F('.5') / hi + 20 * hi * (F('.090') - 1 / (24 * hi)) ** 2 < F('.038')
assert F('.295') + F('.015') > 2 * F('.1544')
assert F('.295') + F('.086') > 2 * F('.19')
print('scalar margins passed')


def maximum_test(t):
    U, J, T = data(t)
    beta = alpha - 1
    k = alpha / beta
    l = k / 2 - 1
    gap = alpha - (1 - t) * U - k * J - l * (1 - t)
    z = t * t
    V, W, _ = data(z)
    low = (1 - t) * V + k * t * (W / z if t.lo > 0 else m(500)) - m(700) * U - m(300) * alpha
    low = minimum(low, l * t - m(300) * beta)
    return (gap + maximum(iv(0), -low) * -maximum(m(4570) * t, U)).lo >= 0

todo = [I(0, m(990).hi)]
while todo:
    t = todo.pop()
    if maximum_test(t):
        continue
    if t.hi - t.lo < S // 1000000:
        raise ValueError(t.lo / S)
    todo.extend(split(t))
print('maximum passed')


def virtual_test(t):
    s = 1 - t
    H = rat(2, 3)
    h = s * H
    u = s / 3
    U, J, T = data(t)
    V, K, _ = data(h)
    W, N, _ = data(u)
    D = (J - K).pos() / (U + H * V)
    d = D / t
    g = K + D * H * V
    Gi = N + D * W / 3
    b2 = t * t / 24
    b3 = t * t * t / 40
    b4 = 15 * t * t * t * t / 896
    B = b2 * (1 - 4 * d).pos() + b3 * (1 - 6 * d).pos() + b4 * (1 - 8 * d).pos() + (T - b3 - b4).pos() * (1 - 10 * d).pos()
    A = h * V / 2 - K + D * H * (iv(1) / (1 - h).root() - V) / 2
    margin = minimum(minimum(m(160) - m(560) * g - m(281) * Gi, m(145) - m(348) * g - m(255) * Gi), minimum(m(130) - m(187) * g - m(228) * Gi, rat(1135, 10000) - m(199) * Gi))
    return (margin - maximum(A, B)).lo >= 0

todo = [I(m(400).lo, S)]
while todo:
    t = todo.pop()
    if virtual_test(t):
        continue
    if t.hi - t.lo < S // 100000:
        raise ValueError(t.lo / S)
    todo.extend(split(t))
print('virtual passed')
assert data(m(600))[1].lo > 2 * data(m(267))[1].hi
z = m(400)
U, J, _ = data(z)
assert (z * U / 2 - J - m(61) * z * z).hi <= 0
assert ((iv(1) / (1 - z).root() - U) / 2 - m(304) * z).hi <= 0
for j in range(200, 400):
    t = I(m(j).lo, m(j + 1).hi)
    u = (1 - t) / 3
    U, J, _ = data(t)
    W, N, _ = data(u)
    g = maximum(m(150), J)
    A = t * U / 2 - J + (g - J).pos() * (iv(1) / (1 - t).root() - U) / (2 * U)
    margin = minimum(minimum(m(160) - m(560) * g - m(281) * N, m(145) - m(348) * g - m(255) * N), minimum(m(130) - m(187) * g - m(228) * N, rat(1135, 10000) - m(199) * N))
    assert N.hi < g.lo and margin.lo >= max(A.hi, (u * W / 2 - N).hi), j
print('small ok')


def edge_test(t, y, R, n):
    # The index selects equal weights or one of the two half orders.
    s = 1 - t
    H = (1 - y) / (1 + R)
    h = s * H
    Y = H * R
    k = s * Y
    if t.hi < k.lo or (n != 2 and t.hi < h.lo) or (3 * y * s + maximum(t, h)).lo > S:
        return True
    U, J, T = data(t)
    V, K, _ = data(h)
    W, N, _ = data(k)
    wt, wh = [(1, 1), (2, 1), (1, 2)][n]
    num = wh * J - wt * K + (wt - wh) * N
    if num.hi < 0:
        return True
    den = wh * U + wt * H * V + (wh - wt) * Y * W
    if den.lo <= 0:
        return False
    D = num.pos() / den
    d = D / t
    G = N + D * Y * W
    Z = (K - N + D * (H * V - Y * W)).pos() * (2 if n == 1 else 1)
    g = K + D * H * V if n != 1 else J - D * U
    g = minimum(g, G + Z)
    b2 = t * t / 24
    b3 = t * t * t / 40
    b4 = 15 * t * t * t * t / 896
    B = b2 * (1 - 4 * d).pos() + b3 * (1 - 6 * d).pos() + b4 * (1 - 8 * d).pos() + (T - b3 - b4).pos() * (1 - 10 * d).pos()

    def small(x, R):
        if x.hi <= m(50).hi:
            return s * R * R * (m(61) * s + m(190) * D)
        x = I(x.hi, x.hi)
        V, K, _ = data(x)
        return x * V / 2 - K + D * R * (iv(1) / (1 - x).root() - V) / 2
    A = small(h, H)
    C = small(k, Y)
    if n == 1:
        leaf, center = (B, A)
    else:
        leaf, center = (A, B)
    Ui, Ji, _ = data(s * y)
    Gi = Ji + D * y * Ui
    K = G + (Z / 2 if n else 2 * Z / 3)
    margin = minimum(minimum(m(160) - m(560) * K - m(281) * Gi, m(145) - m(348) * K - m(255) * Gi), minimum(m(130) - m(187) * K - m(228) * Gi, rat(1135, 10000) - m(199) * Gi))
    if not n:
        if not ((margin - maximum(A, B) - m(160) * Z).lo >= 0 and (m(122) + m(81) * K - m(310) * Z - maximum(A, B) - small(s * y, y)).lo >= 0):
            return False
    else:
        cost = maximum(maximum(center, C), small(s * y, y))
        if (margin - cost - m(130) * Z).lo < 0 or (margin - leaf - m(65) * Z).lo < 0:
            return False
        if not (m(122) + m(81) * K - m(295) * Z - maximum(A, B) - small(s * y, y)).lo >= 0:
            return False
    if t.hi <= m(400).hi:
        v = s / 4 + D * (t - s) / (2 * t) - iv(1) / (500 * t)
    elif t.lo >= m(900).lo:
        v = s / 4 + D * (1 - (1 + s.root()) / (2 * t)) / 2
    else:

        def phi(a):
            p = (m(750) - 2 * a).pos()
            return m(500) - a + p * p / (4 * (a - m(125)))
        v = s / 4 + minimum(-s * d * phi(t / (2 * s)), rat(3, 16) * s * t * maximum(t, minimum(iv(1), s / t)) - d * phi(1 - s.root()) / s.root())
    if t.hi <= m(900).hi:
        v = maximum(v, s / 4 + D * (t - s) / (2 * t) - iv(1) / (500 * t))
    main = H * t * v - B - A
    other = Y * t * v - B - C
    both = H * Y * s * (s / 4 + D) - A - C
    good = h.hi <= m(50).hi and (H * Y * (s / 4 + D) - (H * H + Y * Y) * (m(61) * s + m(190) * D)).lo >= 0
    if v.lo <= 0 or max(A.hi, B.hi, C.hi) > (m(17) if not n else m(34)).lo or g.hi > (m(270) if not n else m(360)).lo:
        return False
    r = minimum(iv(1), maximum(k / t, R)) if n == 2 else R
    if not n:
        b = maximum(m(1), rat(594, 10000) - m(205) * r)
        a = maximum(maximum(m(95), m(119) + m(48) * r - m(100) * y / (1 - y)), 2 * r * (m(150) + b))
        return (main - (a + rat(1, 10 ** 9)) * Z).lo > 0 and (other + b * Z).lo >= 0 and (good or (both + b * Z).lo >= 0)
    b = maximum(m(4), m(95) - m(160) * r)
    a = m(21) + r * (m(95) + b)
    e, f = (b, m(21)) if n == 1 else (m(21), b)
    return (main - (a + rat(1, 10 ** 9)) * Z).lo > 0 and (other + e * Z).lo >= 0 and (good or (both + f * Z).lo >= 0)



def run(n):
    st = [(I(a * S // 100, b * S // 100), I(c * S // 100, d), I(0, S)) for a, b in [(25, 40), (40, 90), (90, 100)] for c, d in [(0, 8 * S // 100), (8, rat(1, 3).hi)]]
    count = 0
    while st:
        box = st.pop()
        count += 1
        if edge_test(*box, n):
            continue
        wid = [(x.hi - x.lo) * w for x, w in zip(box, [3, 1, 1])]
        if max(wid) < S // 10000:
            raise ValueError(n, count, [(a.lo / S, a.hi / S) for a in box])
        j = wid.index(max(wid))
        for a in reversed(split(box[j])):
            st.append(box[:j] + (a,) + box[j + 1:])
    return count

for n in range(3):
    print('edges', n, run(n), time.monotonic() - start, flush=True)

# Ordered contributions on the binary mesh.
D = 2**24
H = 2**90
N = 16


def ceil(a, b):
    return -((-a) // b)


@cache
def uj(t):
    """Approximate U_t and J_t at a mesh point using the finer scale H.
    Total error before final flooring is less than one unit at scale D.
    """
    if t == 0:
        return D, 0
    z = t * (H // D)
    x = isqrt(z * H)
    y = isqrt((H - z) * H)
    w = x * H // (H + y)
    for _ in range(3):
        w = w * H // (H + isqrt(H * H + w * w))
    a = 0
    for j in range(25, -1, -1):
        a = H // (2*j + 1) - a * w * w // (H * H)
    arc = 16 * w * a // H
    return arc * D // x, (y + arc * x // H - H) * D // H


def root(t):
    return isqrt(t * D)


def loU(t):
    return max(D, uj(t)[0] - 1)


def hiU(t):
    return uj(t)[0] + 2


def loJ(t):
    return max(0, uj(t)[1] - 1)


def hiJ(t):
    return uj(t)[1] + 2


def loss_upper(t, p):
    if p == D:
        return ceil(t * hiU(t), 2*D) - loJ(t)
    return ceil((p * hiJ(t) - D * loJ(t*p//D)) * D, p * (D-p))


def w_lower(t, p):
    if not p:
        return loU(t) - D
    return max(0, (loU(t) - hiU(ceil(t*p, D))) * D // (D-p))


def w_upper(t, p):
    if p == D:
        return ceil(ceil(D*D, root(D-t)) - loU(t), 2)
    return ceil((hiU(t) - loU(t*p//D)) * D, D-p)


@cache
def table(l, t):
    """Enclosures for test square in [l,t], source square in [p,q]."""
    rows = []
    for j in range(N):
        p, q = j*D//N, (j+1)*D//N
        y = root(D - l*p//D) + 1
        c = D**3 // (2*y*(D+y)) - D//8
        loss = loss_upper(t, q)
        wl = w_lower(l, p)
        wu = w_upper(t, q) if t < D else None
        if not l:
            # E handled separately via the bound on the product |a| E.
            e = 0
        elif q < l:
            num = ceil(hiU(q)*D, root(l)) - loU(l)
            e = ceil(num*D, D-q if num >= 0 else D-p)
        else:
            r = max(l, p)
            e = ceil(hiU(t)*D, root(r) + r)
        rows.append((c, loss, wl, wu, e))
    return rows


def coeff(l, t, g, G):
    """Enclose (teacher weight - J)/U."""
    a, b = (g-hiJ(t))*D, (G-loJ(l))*D
    return a // (hiU(t) if a > 0 else loU(l)), ceil(b, loU(l) if b > 0 else hiU(t))


def part(I,K,cap=1000):
    """Lower bound for one ordered contribution."""
    l, t, a, b = I
    h, Ht, d, _ = K
    r = min(D, ceil(Ht*D, D-t)) if t < D else (D if Ht else 0)
    r=min(r,ceil(cap*D,1000))
    factor = l * (h + 2*max(d, 0)) // D
    const = max(0, a)*h // (4*D)
    if not l and a < 0:
        const -= ceil((root(t)+1) * hiU(t)*r, 2*D*D)
    values = []
    for c, loss, wl, wu, e in table(l, t):
        z = wl*(D-r) - r*e
        # Maximize a*((1-r)W-rE) for negative coefficients, in scale D^2.
        cost = ceil(min(0, b if z >= 0 else a)*z, D)
        if b >= 0:
            cost = max(cost, b*wu)
        values.append((factor*c - cost)//D - loss)
    return const + min(values)




def interior_test(box, c, n, gk, gi):
    weights = [(100, 100), (100, (100 + gk) // 2), ((100 + gk) // 2, 100)][n] + (gk, gi)
    K = sum(weights[:3])
    if gi * 3 > K:
        return False
    g, G = (D * c // 1000, ceil(D * c, 1000))
    Z = 100 - gk
    a = min((p * D // 10000 - ceil(G * (z * K + 843 * gi + 3 * Z * (160 if not n else 130)), 300000) for p, z in [(1600, 560), (1450, 348), (1300, 187), (1135, 0)]))
    b = 1219 * D // 10000 + (g * 80 * K - G * 3 * Z * 295) // 300000
    if min(a, b) < 0:
        return False
    I = []
    for i, ((l, t), f) in enumerate(zip(box, weights)):
        x, y = coeff(l, t, g * f // 100, ceil(G * f, 100))
        if t == D and y >= 0:
            return False
        I.append((l, t, x, y))
        allow = a + (g * Z * 65 // 100000 if n and i == n - 1 else 0)
        if any((loss + ceil(y * (wu if y >= 0 else wl), D) > allow for _, loss, wl, wu, _ in table(l, t))):
            return False
    M, A, C = [(95, 59, 59), (21, 95, 21), (21, 21, 95)][n]
    for j, k, cost in [(0, 1, -M), (0, 2, A), (1, 2, C), (0, 3, 0), (1, 3, 0), (2, 3, 0)]:
        if part(I[j], I[k], [0, 667, 334, 334][k] if not j else 1000) + part(I[k], I[j]) + ((g if cost >= 0 else G) * cost * Z // 100000 if k != 3 else b) < 0:
            return False
    return True



def interior(n):
    stack = [[(28 * D // 100, ceil(60 * D, 100)), (0, D // 2), (0, 0), (0, D // 3 + 1)]]
    count = 0
    while stack:
        box = stack.pop()
        (t, T), (h, H), (k, K), (u, U) = box
        if T < h or H < k or 3 * (h + k) > 2 * (D - t):
            continue
        H = min(H, T, ceil(2 * (D - t), 3) - k)
        K = min(K, H, ceil(D - t, 3))
        box = [(max(t, h), T), (max(h, k), H), (k, K), (u, min(U, ceil(D - t, 3)))]
        if any((l > h for l, h in box)):
            continue
        count += 1
        if any((interior_test(box, c, n, gk, gi) for gi in ([0] if not box[3][0] else [30, 50, 45, 20, 10, 0] if not n else [30, 20, 10, 0]) for gk in [0] for c in [200, 240, 280, 300, 160, 320, 350, 180, 220, 260, 140, 120, 100, 330, 310, 290, 270, 250, 230, 210, 190, 170, 150])):
            continue
        i = max(range(4), key=lambda j: (box[j][1] - box[j][0]) * [1, 1, 1, 0.25][j])
        l, t = box[i]
        if t - l <= D // 1024:
            raise ArithmeticError((n, count, [(a / D, b / D) for a, b in box]))
        mid = (l + t) // 2
        for sub in [(l, mid), (mid, t)]:
            stack.append(box[:i] + [sub] + box[i + 1:])
    return count

print('interior', *[interior(k) for k in range(3)], flush=True)


def leading_test(box, c, sphere, Gk, Gi, rho, shift):
    # Percent outputs, with scale enclosed by g/D and G/D.
    weights = (100, rho + (100 - rho) * Gk // 100, Gk, c if sphere else Gi)
    if shift:
        if weights[3] * 3 > sum(weights[:3]):
            return False
    elif weights[3] * 2 > 100 + Gk:
        return False
    if sphere:
        num = sum((loJ(l) * D // hiU(t) for l, t in box))
        den = sum((ceil(f * D * D, loU(l)) for (l, t), f in zip(box, weights)))
        g = num * 100 * D // den
        num = sum((ceil(hiJ(t) * D, loU(l)) for l, t in box))
        den = sum((f * D * D // hiU(t) for (l, t), f in zip(box, weights)))
        G = ceil(num * 100 * D, den)
    else:
        g, G = (D * c // 100, ceil(D * c, 100))
    if G > D * 6 // 10 or g <= 0:
        return False
    K = 3 * Gk + (100 - Gk) * (100 + rho) // 100
    slack = min((p * D * 300 // G - z * K - w * weights[3] * 3 for p, z, w in [(1600, 5600, 2810), (1450, 3480, 2550), (1300, 1870, 2280), (1135, 0, 1990)]))
    pair = 1220 * D * 300 // G + 810 * K
    if shift:
        return shifted_bounds(box, weights, g, G, K, slack, pair)
    slack -= (-550 + 1100 * rho // 50) * (100 - Gk) * 3
    pair -= 3 * (150 + 710 * rho // 50) * (100 - Gk)
    I = []
    for (l, t), f in zip(box, weights):
        a, b = coeff(l, t, g * f // 100, ceil(G * f, 100))
        if t == D and b >= 0:
            return False
        I.append((l, t, a, b))
        allow = slack - 650 * rho // 50 * (100 - Gk) * 3 if len(I) == 3 else slack
        if allow < 0 or pair < 0:
            return False
        if any((loss + ceil(b * (wu if b >= 0 else wl), D) > g * allow // 3000000 for _, loss, wl, wu, _ in table(l, t))):
            return False
    for j, k, cost in [(0, 1, 95 - 116 * rho // 50), (0, 2, 95), (1, 2, 10 + 11 * rho // 50), (0, 3, 0), (1, 3, 0), (2, 3, 0)]:
        if part(I[j], I[k], [0, 667, 334, 1000][k] if not j else 1000) + part(I[k], I[j]) + ((g if cost >= 0 else G) * cost * (100 - Gk) // 100000 if k != 3 else g * pair // 3000000) < 0:
            return False
    return True



def shifted_bounds(box, weights, g, G, K, slack, pair):
    if slack < 1080 * K or pair < 4500 * K:
        return False
    I = []
    losses = []
    for (l, t), f in zip(box, weights):
        a, b = coeff(l, t, g * f // 100, ceil(G * f, 100))
        if t == D and b >= 0:
            return False
        I.append((l, t, a, b))
        losses.append(max([0] + [loss + ceil(b * (wu if b >= 0 else wl), D) for _, loss, wl, wu, _ in table(l, t)]))
    W = [g * 90 * w // 100000 for w in weights]
    ca = (slack - 1080 * K) * g // 3000000
    cn = (pair - 4500 * K) * g // 3000000
    ca -= max([0] + [v - w for v, w in zip(losses, W[:3] + [0])])
    cn -= max([0] + [-part(I[j], I[3]) - part(I[3], I[j]) - W[j] for j in range(3)])
    if min(ca, cn) < 0:
        return False
    cost = []
    for j, k in [(0, 1), (0, 2), (1, 2)]:
        cost.append(max(0, -part(I[j], I[k], [0, 667, 334][k] if not j else 1000) - part(I[k], I[j]) - W[j] - W[k]))
    return max(2 * max(cost), sum(cost)) <= min(10 * ca, cn)



def leading(sp, plane, axis, shift):
    if shift:
        scales = [33, 50, 40, 55, 60, 20, 10, 0, 30, 45, 25, 15] if sp else [30, 39, 24, 20, 34, 44, 48, 27]
        third = [20, 40, 60, 0, 80]
        distinguished = [33, 0, 50, 20]
        ratios = [50, 25, 0]
    else:
        scales = [50, 48, 44, 40, 70, 15, 0, 60, 30, 20, 45, 35, 25] if sp else [30, 39, 24, 20, 34, 44, 48, 27, 22, 25, 26, 28, 32, 36, 40, 42, 45]
        third = [20, 40, 60, 0]
        distinguished = [50, 0, 30]
        ratios = [0, 25, 50]
    if axis:
        third = [0]
    if axis == 1:
        ratios = [0]
    if sp or plane:
        distinguished = [0]
    stack = [[(39 * D // 100, D), (0, 0 if axis == 1 else D // 2), (0, 0 if axis else D // 4), (0, 0 if plane else D)]]
    count = 0
    while stack:
        box = stack.pop()
        s = sum((l for l, t in box))
        S = sum((t for l, t in box))
        if s > D or (sp and S < D):
            continue
        box = [(max(l, D - S + t) if sp else l, min(t, D - s + l)) for l, t in box]
        (t, T), (h, H), (k, K), (u, U) = box
        if T < h or H < k or 3 * (h + k) > 2 * (D - t):
            continue
        if not sp and axis != 1 and (3 * U < D - T):
            continue
        if not sp and axis != 1 and shift:
            u = max(u, (D - T) // 3)
        H = min(H, T, ceil(2 * (D - t), 3) - k)
        K = min(K, H, ceil(D - t, 3))
        box = [(max(t, h), T), (max(h, k), H), (k, K), (u, U)]
        if any((l > h for l, h in box)):
            continue
        count += 1
        for c in scales:
            if any((leading_test(box, c, sp, gk, gi, rho, shift) for gk in third for gi in distinguished for rho in ratios)):
                break
        else:
            i = max(range(4), key=lambda j: (box[j][1] - box[j][0]) * [1, 1, 1, 1 if sp else 0.1][j])
            l, t = box[i]
            if t - l <= D // (2048 if shift else 16384):
                raise ArithmeticError((sp, count, [(a / D, b / D) for a, b in box]))
            mid = (l + t) // 2
            for sub in [(l, mid), (mid, t)]:
                stack.append(box[:i] + [sub] + box[i + 1:])
    return count

for shift in [False, True]:
    for mode in [4, 5, 3, 7, 8, 6, 1, 2, 0]:
        print('shift' if shift else 'aux', mode, leading(mode % 3 == 1, mode % 3 == 2, mode // 3, shift), flush=True)


# Record inequalities and exact dual certificates.
def rows(edges, d, price, slots):
    # Coefficients in thousandths. Each entry is (column, coefficient).
    X,A,N = range(3)
    c = range(3,12)
    a = [range(i,i+3) for i in range(12,39,3)]
    f = [range(i,i+9) for i in range(39,120,9)]
    B,n,H,K = [range(i,i+9) for i in range(120,156,9)]
    D = 4570 + d*1000
    def increasing(i,j):
        for v in [B,n,H,K,*zip(*a)]:
            yield [(v[i],1000),(v[j],-1000)]
    yield [(N,300),(X,-1000)]
    for t,(j,k) in enumerate(edges):
        base=[(c[t],1000)]
        if k==3:
            base.extend([(X,-1000),(B[t],-1000),(K[t],700),(N,300)])
        else:
            base.append((a[t][k],-1000))
        yield base+[(a[t][j],1570),(n[t],-570)]
        yield base+[(n[t],1000)]
        if 0<t<6:
            yield from increasing(t-1,t)
        yield [(B[t],1000),(H[t],-price),(K[t],-590)]
        yield [(H[t],1000),(A,-1000)]
        yield [(K[t],1000),(N,-1000)]
        if d<4:
            yield [(H[t],1000),(K[t],700),(X,-1000),(N,300),(B[t],2999-D),(n[t],D)]+[(r,-1000) for r in a[t]]
        for u in range(3):
            yield [(a[t][u],2280),(B[t],-2280)]+[(f[t][z],-1000) for z,(v,_) in enumerate(edges) if v==u]
        for z,(_,v) in enumerate(edges):
            yield [(f[t][z],1000),(c[z],-1000)]
            yield [(f[t][z],1000)]+([(a[t][v],-1000)] if v!=3 else [(X,-1000),(H[t],-price),(N,300)])
    for k,(lo,hi) in enumerate(slots):
        if lo:
            yield from increasing(lo-1,k+6)
        if hi<6:
            yield from increasing(k+6,hi)
    yield [(A,1000),(N,1000),(X,D-1000)]

def certify(matrix, active, tight):
    # Recover multipliers on active rows using tight columns.
    equations=[{} for _ in range(156)]
    rhs=[1000 if 3<=j<12 else 0 for j in range(156)]
    for i,row in enumerate(matrix):
        if active>>i & 1:
            for j,u in row:
                equations[j][i]=u
    todo={j for j in range(156) if tight>>j & 1 and equations[j]}
    steps=[]
    while todo:
        j=min(todo,key=lambda j:len(equations[j]))
        todo.remove(j)
        row=equations[j]
        if not row:
            continue
        i=next(iter(row))
        steps.append((i,j))
        for k in todo:
            eq=equations[k]
            if i not in eq:continue
            u,v=eq[i],row[i]
            rhs[k]=v*rhs[k]-u*rhs[j]
            equations[k]={s:x for s in eq.keys()|row.keys() if (x:=v*eq.get(s,0)-u*row.get(s,0))}
            factor=gcd(rhs[k],*equations[k].values()) or 1
            rhs[k]//=factor
            equations[k]={s:x//factor for s,x in equations[k].items()}
    y=[Fraction(0)]*len(matrix)
    for i,j in reversed(steps):
        y[i]=(Fraction(rhs[j])-sum(y[k]*v for k,v in equations[j].items()))/equations[j][i]
    assert min(y)>=0
    # Clear denominators and check every column.
    scale=lcm(*(v.denominator for v in y))
    residual=[-1000*scale if 3<=j<12 else 0 for j in range(156)]
    for row,v in zip(matrix,y):
        if v:
            multiplier=int(v*scale)
            for j,u in row:
                residual[j]+=multiplier*u
    assert min(residual)>=0 and y[-1]*1000<2280
    return y[-1]/2280*1000

def orders(edges,d,price,slots=((0,6),)*3):
    flag=next(stream)
    if not flag:
        w,k=max((hi-lo,-k) for k,(lo,hi) in enumerate(slots))
        assert w>0
        k=-k
        lo,hi=slots[k]
        m=(lo+hi)//2
        for child in ((lo,m),(m+1,hi)):
            yield from orders(edges,d,price,slots[:k]+(child,)+slots[k+1:])
    else:
        matrix=list(rows(edges,d,price,slots))
        yield certify(matrix,get_bits(len(matrix)),get_bits(156))

def get_bits(n):
    return int.from_bytes(bytes(next(stream) for _ in range((n+7)//8)),'little')

def check_records():
    links=list(permutations(range(3),2))
    for d,price in enumerate([281,255,228,228,199]):
        bounds=[r for e in permutations(links) if e[0]==(0,1) for r in orders(e+((0,3),(1,3),(2,3)),d,price)]
        assert max(bounds)*1000000 < [999647,996245,980898,987842,983913][d]
        print("records",d,len(bounds),float(max(bounds)),flush=True)
    assert next(stream,None) is None


# Branch flags and masks in depth-first order.
stream=iter(decompress(b64decode("""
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
CA==
""")))
check_records()
print("seconds",time.monotonic()-start)
