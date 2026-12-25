"""Check cost <= c(R) OPT + 2 K* eta (and the sharper observed bound K*) on random and structured instances, exact cost
from mrc.py (rational arithmetic), c(R) and K* in floating point. Predicted order = index order."""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from mrc import run, opt

def eta(p):
    n = len(p); return sum(p[i] - p[k] for i in range(n) for k in range(i + 1, n) if p[i] > p[k])

random.seed(11)
for R in (F(11, 5), F(3), F(6)):
    Rf = float(R); c = Rf * (1 - (1 - (Rf + 2) / Rf**2) ** (Rf / (Rf + 2))); K = (Rf - c) / (Rf - 2)
    worst = 0.0; cnt = 0
    for _ in range(600):
        n = random.randint(2, 9); kind = random.choice(["uni", "geo", "long", "swap"])
        if kind == "uni": p = [F(random.randint(1, 20), random.randint(1, 4)) for _ in range(n)]
        elif kind == "geo": p = [F(3) ** random.randint(0, 5) for _ in range(n)]
        elif kind == "long": p = [F(random.randint(5, 40))] + [F(random.randint(1, 3)) for _ in range(n - 1)]
        else:
            p = sorted(F(random.randint(1, 30)) for _ in range(n)); i = random.randrange(n - 1); p[i], p[i + 1] = p[i + 1], p[i]
        e = eta(p); o = opt(p); cost = float(run(p, R))
        assert cost <= c * float(o) + 2 * K * float(e) + 1e-9, (R, p)
        if e > 0: worst = max(worst, (cost - c * float(o)) / float(e)); cnt += 1
    print("R =", float(R), ": cost <= c OPT + 2 K* eta holds; largest (cost - c OPT)/eta =", round(worst, 4), "(K* =", round(K, 4), ")")
