"""Rational bounds for the boundary of the four-dimensional parameter box.
The examples solve the radial and angular equations of the ReLU kernel
and evaluate the curvature on opposed increments of the forward rows.
"""

from fractions import Fraction as Q
from time import monotonic


def check_box(alpha, L, H, v, b, Z):
    P = Q('3.14')
    j, k = (1-v)/2, (1+v)/2
    t = j*k
    low, high = (1+L*t)/2-b, (1+H/4)/2+b
    h, m = alpha/low, 2*H*alpha**3
    d_min, d = low-k, high-j
    assert 0 < d_min <= d < 1 and 0 < h < Q('.021')
    assert 0 < v < Q('.216') and t > Q('.238')
    assert k < Z < 1-k/(1+2*k) and 1-Z <= Q('.29')

    T, Y, W = 2*d*d, 1/(1-h/P), v*(H/4+2*b)
    V0 = T*h*h*((1+d)**2/2+d*d/12+Q('.1'))
    V = V0 + 4*m*high/alpha
    E = Q('.07')*H*h*h + Q('.16')*m
    A = d**3*h*h/6 + E + h*V/(2*P) + m
    F = V0 + 2*m + 4*(E+Q('.08')*H*h*h)
    G = (W*Y+Q('.64')*H+F)*m/2
    C = min(d_min-h*(Y*W+V)/6-d**3*h*h/6-m, L*t*j-E)
    assert C > 0
    assert L*t*(1+2*k)*(1-k/(1+2*k)-Z)/2 > E

    # Radial signs and the scale equation.
    assert 1-Z-(1-Z)**3*h*h/6 > Q('.27') and Y*h/P < Q('.01')
    assert Q('.99')*P*2*L*low**3 > T*(1+d+Q('.01'))+2*(Q('.16')*H+E)
    D = v*max(abs(1-L*t), abs(1-H/4))/2 + h*Y*W/(2*P)
    den = 4*L*t*t-b-D-A
    assert den > 0
    U = min(Q(1), (b+D+A)/den)*D + A + G/(2*C)
    assert U < b

    # The eta and z faces with the scale bound imposed.
    assert v*(1-H*t)/2-h*Y*v*(H*t+2*U)/(2*P) > A+G/(2*C)
    y = 1-Z
    margin = 4*j*j*(k*y-(1+2*k)*y*y/2)-v*t
    assert L*margin > v*(2*U*Y+(Y-1)*H/4)+F

    # Reconstruction and the normal block.
    assert 2*H*Q('.21')*h*h+2*m*(1+Q('.21')*h*h) < Q('.01')
    assert 2*m+Y*(T*h*h/P+m) < Q('.002')
    assert 2*k/(1+2*k) < Q('.55') and 2*E/Q('.98') < Q('.001')


def certify():
    bands = [
        ('.01', '.1', '3.8', '.01', '.013', '.71'),
        ('.01', '3.8', '4.1', '.19', '.02', '.72'),
        ('.01', '4.1', '4.16', '.212', '.02', '.724'),
        ('.001', '4.16', '4.19', '.2145', '.02', '.725'),
        ('.00001', '4.19', '4.194', '.21515', '.005', '.7255'),
    ]
    total, last = 0, Q('.1')
    for index, band in enumerate(bands):
        alpha, start, end, v, b, Z = map(Q, band)
        assert start == last < end
        count = 0
        while last < end:
            L, H = last, last+Q(1, 1000)
            factor = L if index == 0 else Q(1)
            check_box(alpha, L, H, factor*v, factor*b, Z)
            last = H
            count += 1
        assert last == end
        print('OK', alpha, start, end, count)
        total += count
    assert total == 4094 and last == Q('4.194')


def sample(mp, angle, mass, symmetric=False):
    a, rho = mp.mpf(angle), mp.mpf(mass)
    teachers = [(1, -a), (rho, mp.zero), (1, a)]

    def distance(t):
        return abs(mp.atan2(mp.sin(t), mp.cos(t)))

    def kernel(t):
        g = distance(t)
        return (mp.sin(g)+(mp.pi-g)*mp.cos(g))/mp.pi

    def trial(x, y, n):
        angles = [-a*x, a*y, mp.pi+a*n]
        rhs = mp.matrix([sum(s*kernel(t-u) for s, u in teachers) for t in angles])
        gram = mp.matrix([[kernel(t-u) for u in angles] for t in angles])
        lengths = mp.lu_solve(gram, rhs)
        return teachers + list(zip(-lengths, angles)), angles

    def gradient(x, y, n):
        signed, angles = trial(x, y, n)
        return tuple(sum(s*mp.sin(u-t)*(1-distance(u-t)/mp.pi)
                         for s, u in signed)/a**2 for t in angles)

    v = mp.zero if symmetric else mp.sqrt(max(0, 1-4/rho+a/mp.pi))
    scale = 1+rho*(1-v*v)/4
    guess = ((1-v)/scale, (1+v)/scale, v*mp.mpf('.9'))
    x, y, n = mp.findroot(gradient, guess, tol=mp.mpf('1e-40'))
    signed, angles = trial(x, y, n)
    assert 0 < x < 1 and 0 < y < 1 and -x < n < y
    assert max(map(abs, gradient(x, y, n))) < mp.mpf('1e-30')
    assert max(abs(sum(s*kernel(t-u) for s, u in signed))
               for t in angles) < mp.mpf('1e-50')
    loss = sum(s*p*kernel(t-u) for s, t in signed for p, u in signed)/4
    q = [sum(s*abs(mp.sin(t-u)) for s, t in signed) for u in angles]
    assert loss > 0 and all(s < 0 for s, t in signed[3:])
    assert min(q[:2]) > 0 > q[2]
    gap = angles[1]-angles[0]
    deduction = sum(q[i]/(-2*signed[3+i][0]) for i in range(2))
    test = (gap-mp.sin(gap))/2-mp.sin(gap/2)**2*deduction
    if symmetric:
        assert abs(x-y)+abs(n) < mp.mpf('1e-30') and test < 0
    else:
        assert test > 0
    values = (x, y, n, -signed[-1][0]/a**3, q[2]/a, loss/a**3, test)
    print(angle, mass, *(mp.nstr(c, 9) for c in values))


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    start = monotonic()
    certify()
    from mpmath import mp
    mp.dps = 70
    print('a rho -l/a r/a n/a s/a^3 q(n)/a L/a^3 curvature_test')
    for angle, mass in [('.01', '1'), ('.01', '4'), ('.01', '4.16'),
                        ('.001', '4.19'), ('.00001', '4.194')]:
        sample(mp, angle, mass)
    sample(mp, '.00001', '4.195', symmetric=True)
    print('seconds', round(monotonic()-start, 3))


if __name__ == '__main__':
    main()
