"""Parameter choice of README.md, Theorem 1, in exact integer arithmetic.

lam = floor(log2 n), L = lam - 2, W = 2^L. Y = l + 1 = 2^h: the largest power of two with 18 (S + 1) Y^2 <= n
(needs 72 (S + 1) <= n). p = floor(n / (4Y)), N = ceil(4 (S + 1) Y / L), |P| = pY + 2Y - 1, Q = |P| + 1.
Asserted:
  (1) 1 <= h <= lam and 1 + N + p + Q <= n (node count, padding fills the rest);
  (2) 2 (S + 1) Q <= N p L (the registers of P hold at most half of the bits of M);
  (3) p L >= 2 Y h (S + 1), so N p L <= (S + 1) Q + N T h (S + 1) forces T >= Y;
  (4) 18 (S + 1) (2Y)^2 > n, i.e. Y^2 > n / (72 (S + 1));
  (5) the largest weight H = 2W + Y + 1 is at most n, and 4W <= n.
Theorem 3 (one bit per entry, parent outputs): Y = 2^h the largest power of two with h >= 2 and
9 h (S + 1) Y^2 <= n (needs 288 (S + 1) <= n), p = floor(n / (4Y)), N = 4 (S + 1) Y, Q = pY + 2Y. Asserted:
node count 1 + N + p + Q <= n, 2 (S + 1) Q <= N p, p >= 2 Y h (S + 1) (so N p <= (S + 1) Q + N T h (S + 1)
forces T >= Y), Y^2 > n / (36 lam (S + 1)), and the largest weight Y + 6 <= sqrt n.
"""
import math


def check(n, S):
    lam = n.bit_length() - 1; L = lam - 2; W = 2 ** L
    if 72 * (S + 1) > n: return False
    Y = 2
    while 18 * (S + 1) * (2 * Y) ** 2 <= n: Y *= 2
    h = Y.bit_length() - 1
    p = n // (4 * Y); N = -(-4 * (S + 1) * Y // L); P = p * Y + 2 * Y - 1; Q = P + 1
    assert 18 * (S + 1) * Y * Y <= n and 1 <= h <= lam                      # (1)
    assert 1 + N + p + Q <= n, (n, S)
    assert 2 * (S + 1) * Q <= N * p * L                                      # (2)
    assert p * L >= 2 * Y * h * (S + 1), (n, S)                              # (3)
    assert 18 * (S + 1) * (2 * Y) ** 2 > n and 72 * (S + 1) * Y * Y > n     # (4)
    assert 4 * W <= n and 2 * W + Y + 1 <= n                                 # (5)
    return True


def check_bit(n, S):
    lam = n.bit_length() - 1
    if 288 * (S + 1) > n: return False
    Y, h = 4, 2
    while 9 * (h + 1) * (S + 1) * (2 * Y) ** 2 <= n: Y *= 2; h += 1
    p = n // (4 * Y); N = 4 * (S + 1) * Y; Q = p * Y + 2 * Y
    assert 9 * h * (S + 1) * Y * Y <= n and h + 1 <= lam
    assert 1 + N + p + Q <= n and 2 * (S + 1) * Q <= N * p, (n, S)
    assert p >= 2 * Y * h * (S + 1), (n, S)
    assert 36 * lam * (S + 1) * Y * Y > n and Y + 6 <= math.isqrt(n), (n, S)
    return True


if __name__ == "__main__":
    runs = 0
    for e in range(8, 64):
        for n in (2 ** e, 2 ** e + 2 ** (e - 1), 2 ** (e + 1) - 1):
            S = 0
            while check(n, S):
                runs += 1; S = 2 * S + 1
            for S in (e, e * e, math.isqrt(n), n // 72 - 1):
                if S >= 0 and check(n, S): runs += 1
    bit = 0
    for e in range(9, 64):
        for n in (2 ** e, 2 ** e + 2 ** (e - 1), 2 ** (e + 1) - 1):
            S = 0
            while check_bit(n, S):
                bit += 1; S = 2 * S + 1
            for S in (e, e * e, math.isqrt(n), n // 288 - 1):
                if S >= 0 and check_bit(n, S): bit += 1
    print('ok', runs, 'parameter sets;', bit, 'for Theorem 3')
