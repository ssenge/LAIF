"""Event simulation for PROOF.md, Section 2. Runs PSJF, SRPT, RS and a randomised policy that makes arbitrary choices allowed by
conditions (A) and (B). On every sample path it asserts (A), (B) and the pathwise bounds of Steps 1 and 3 in the proof of Theorem 1(c); on average it compares the
relevant work and the mean response time with the formulas. Usage: python check_policies.py [jobs] ."""
import math, random, sys

RS_ = (0.3, 0.8, 1.7)                                     # thresholds r

def busy_run(arr, policy, seed):
    """arr = list of (time, size, label). Returns mean response time and, per r, mean over jobs of int W_r dt."""
    rng = random.Random(seed); J = []; now = 0.0; i = 0; n = len(arr); tot = 0.0; clock = 0
    IW = [0.0] * 3; left = [0.0] * 3; right = [0.0] * 3; cur = None; decide = False
    while i < n or J:
        if not J:
            now = arr[i][0]
        if i < n and arr[i][0] <= now:
            t, s, u = arr[i]; i += 1; b = dict(s=s, u=u, q=s, a=t, no=i, last=-1.0, wait=[0.0] * 3, comp=[0.0] * 3)
            for k, r in enumerate(RS_):
                H = 0.0
                for c in J:
                    if c["last"] >= 0 and (s, u) < (c["s"], c["u"]) and c["q"] <= r:
                        H += c["q"]
                    if c["s"] > r and c["q"] <= r and (s, u) < (c["s"], c["u"]):
                        c["comp"][k] += c["q"] * s       # compensator of the waiting integral of c
                if s > r: right[k] += s * H
            J.append(b); decide = True
            continue
        if decide:
            decide = False
            if policy == "PSJF": cur = min(J, key=lambda j: (j["s"], j["u"]))
            elif policy == "SRPT": cur = min(J, key=lambda j: j["q"])
            elif policy == "RS": cur = min(J, key=lambda j: j["q"] * j["s"])
            else:
                started = [c for c in J if c["last"] >= 0]
                ok = [b for b in J if all(a["s"] >= b["q"] for a in J if a is not b)
                      and all(b["a"] >= c["last"] and (b["s"], b["u"]) < (c["s"], c["u"]) for c in started if c is not b)]
                assert ok; cur = rng.choice(ok)
            for a in J:                                   # conditions (A) and (B)
                if a is not cur:
                    assert a["s"] >= cur["q"]
                    if a["last"] >= 0: assert cur["a"] >= a["last"] and (cur["s"], cur["u"]) < (a["s"], a["u"])
        nxt = arr[i][0] if i < n else math.inf
        done = now + cur["q"] <= nxt; d = cur["q"] if done else nxt - now; q0 = cur["q"]; q1 = 0.0 if done else q0 - d
        for k, r in enumerate(RS_):
            oth = 0.0
            for j in J:
                if j is not cur and j["q"] <= r:
                    oth += j["q"]
                    if j["s"] > r: j["wait"][k] += j["q"] * d
            d1 = max(0.0, q0 - max(r, q1)); a0 = min(q0, r); d2 = max(0.0, a0 - q1)
            IW[k] += oth * (d1 + d2) + ((a0 * a0 - q1 * q1) / 2 if d2 > 0 else 0.0); left[k] += oth * d1
            if q0 > r >= q1: left[k] += r * oth
        now = now + d if done else nxt; cur["q"] = q1; cur["last"] = now
        if done:
            tot += now - cur["a"]; J.remove(cur); decide = True
            for k in range(3): assert cur["wait"][k] <= cur["comp"][k] + 1e-6
    for k in range(3): assert left[k] <= right[k] * (1 + 1e-9) + 1e-6, (policy, k, left[k], right[k])
    return tot / n, [x / n for x in IW], [x / n for x in left], [x / n for x in right]

def exp_formulas(rho):
    """sizes Exp(1): lambda = rho; mean int W_r dt per job under SRPT and PSJF from (2.7) and Step 4; mean response times by quadrature."""
    R = lambda x: rho * (1 - (1 + x) * math.exp(-x)); m2 = lambda x: 2 - (x * x + 2 * x + 2) * math.exp(-x)
    def integ(f, a, b, n=4000):
        h = (b - a) / n; return h * sum(f(a + (j + .5) * h) for j in range(n))
    G = lambda r: integ(lambda x: math.exp(-x) / (1 - R(x)), r, r + 40)
    sr = [(m2(r) + r * r * math.exp(-r)) / (2 * (1 - R(r))) for r in RS_]
    ps = [(m2(r) / (1 - R(r)) + r * r * G(r)) / 2 for r in RS_]
    Tp = integ(lambda x: math.exp(-x) * (rho * m2(x) / (2 * (1 - R(x))**2) + x / (1 - R(x))), 0, 40)
    Ts = integ(lambda r: (rho * m2(r) / r**2 + rho * math.exp(-r)) / (1 - R(r)) / 2, 0, 40) / rho
    Ts += integ(lambda r: rho * m2(r) / r**2 / (1 - R(r)) / 2, 40, 4000) / rho + 2 / 4000 / (1 - rho) / 2
    return Tp, Ts, ps, sr

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 40000
    print("columns: policy, mean response time, mean int W_r dt per job for r =", RS_)
    laws = {"exponential": lambda g: g.expovariate(1), "near-equal": lambda g: 1 + 1e-4 * g.random(),
            "two sizes": lambda g: (0.9 if g.random() < .6 else 2.0) * (1 + 1e-4 * g.random()), "ties": lambda g: g.choice([0.5, 1.0, 2.0])}
    mean = {"exponential": 1, "near-equal": 1.00005, "two sizes": 1.34 * 1.00005, "ties": 3.5 / 3}
    for name, law in laws.items():
        rho = .766 if name != "exponential" else .7
        g = random.Random(5); t = 0.0; arr = []
        for _ in range(n):
            t += g.expovariate(rho / mean[name]); arr.append((t, law(g), g.random()))
        res = {}
        for pol in ("PSJF", "SRPT", "RS", "random"):
            res[pol] = busy_run(arr, pol, 7); T, W, a, b = res[pol]
            print(f"{name:12s} {pol:7s} T={T:.4f} W={[round(x, 4) for x in W]} partial-work terms {[round(x, 4) for x in a]} <= {[round(x, 4) for x in b]}")
        for pol in ("SRPT", "RS", "random"):              # order of the means (sampling error allowed: 1 percent)
            assert res["SRPT"][0] <= res[pol][0] + 1e-9 and res[pol][0] <= res["PSJF"][0] * 1.01
            assert all(x <= y * 1.01 + 1e-9 for x, y in zip(res[pol][1], res["PSJF"][1]))
        assert all(x <= 1e-9 for x in res["SRPT"][2])     # no partial-work terms under SRPT
        if name == "exponential":
            Tp, Ts, ps, sr = exp_formulas(rho); print("  formulas: PSJF", Tp, ps, " SRPT", Ts, sr)
            if n >= 100000:
                for x, y in zip([res["PSJF"][0], res["SRPT"][0], *res["PSJF"][1], *res["SRPT"][1]], [Tp, Ts, *ps, *sr]): assert abs(x / y - 1) < .05
        if name == "near-equal":
            L = -math.log(1 - rho); print("  formulas: PSJF", (math.exp(L) - 1 + L) / 2 / rho, " SRPT", math.sinh(L) / rho)
    print("all checks passed")
