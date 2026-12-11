"""Checks for the well-conditioned tester lemma (r-th Schmidt coefficient >= beta' at every cut).

(F)  For a word type with >= 1 bad letter and every good count c_i >= N beta'/2, the Schur <= r acceptance
     f(type) (= Pr[LDS <= r] for a uniform arrangement) is <= eta := (2 r ln(N beta') + r) / (N beta').
(B)  For i.i.d. words from a spectrum with r good letters of mass >= beta' and bad mass u:
     B_1 = Pr[>= 1 bad letter and LDS <= r] <= eta (1 - a^N) + r exp(-N beta'/8), a = 1 - u.
Monte Carlo; the bound is loose, so a 4-sigma margin is enough.
"""
import bisect, math, random

def lds(word):  # longest strictly decreasing subsequence = number of RSK rows
    tails = []
    for x in word:
        y = -x
        i = bisect.bisect_left(tails, y)
        if i == len(tails): tails.append(y)
        else: tails[i] = y
    return len(tails)

def eta(N, r, b):
    return (2 * r * math.log(N * b) + r) / (N * b)

def check_F(rng, N, r, b, counts_bad, samples):
    good = [max(math.ceil(N * b / 2), 1)] * r
    good[0] = N - sum(good[1:]) - sum(counts_bad)
    word = [i for i, c in enumerate(good) for _ in range(c)]
    word += [r + t for t, c in enumerate(counts_bad) for _ in range(c)]
    acc = 0
    for _ in range(samples):
        rng.shuffle(word)
        acc += lds(word) <= r
    f = acc / samples
    bound = eta(N, r, b)
    err = 4 * math.sqrt(max(f, 1 / samples) / samples)
    assert f <= bound + err, (N, r, b, counts_bad, f, bound)
    return f, bound

def check_B(rng, N, r, b, u, nbad, samples):
    spec = [b] * r
    spec[0] = 1 - u - b * (r - 1)
    spec += [u / nbad] * nbad
    letters = list(range(len(spec)))
    B = 0
    for _ in range(samples):
        w = rng.choices(letters, spec, k=N)
        B += (max(w) >= r) and lds(w) <= r
    B /= samples
    bound = eta(N, r, b) * (1 - (1 - u) ** N) + r * math.exp(-N * b / 8)
    err = 4 * math.sqrt(max(B, 1 / samples) / samples)
    assert B <= bound + err, (N, r, b, u, B, bound)
    return B, bound

if __name__ == "__main__":
    rng = random.Random(1)
    for (N, r, b, cb) in [(200, 2, 0.2, [1]), (200, 2, 0.1, [1]), (400, 2, 0.05, [2]), (400, 3, 0.1, [1]),
                          (400, 3, 0.1, [1, 1]), (800, 2, 0.02, [1]), (800, 4, 0.05, [3])]:
        f, bd = check_F(rng, N, r, b, cb, 3000)
        print(f"F N={N} r={r} b={b} bad={cb}: f={f:.4f} <= eta={bd:.4f}")
    for (N, r, b, u, nb) in [(200, 2, 0.2, 0.01, 1), (200, 2, 0.1, 0.002, 3), (400, 3, 0.1, 0.005, 2),
                             (400, 2, 0.05, 0.02, 1)]:
        B, bd = check_B(rng, N, r, b, u, nb, 3000)
        print(f"B N={N} r={r} b={b} u={u}: B1={B:.4f} <= {bd:.4f}")
    print("all asserts passed")
