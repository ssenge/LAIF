"""Coordinate search over a sign-symmetric profile on power-law buckets; prints the best r."""
import os, sys, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from lp3and import solve
L, g, k, budget = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
x = np.linspace(-1, 1, L + 1); e = np.sign(x) * np.abs(x) ** g; m = (e[:-1] + e[1:]) / 2
def sym(r):
    r = r.copy()
    for i in range(L // 2): r[L - 1 - i] = 1 - r[i]
    return r
r = sym(np.clip((1 + k * m) / 2, 0, 1)); best = solve(e, r)[0]; t0 = time.time(); step = 0.04
while step > 0.002 and time.time() - t0 < budget:
    imp = False
    for i in range(L // 2):
        for d in (step, -step):
            r2 = r.copy(); r2[i] = min(1, max(0, r2[i] + d)); r2 = sym(r2)
            v = solve(e, r2)[0]
            if v > best + 1e-7: best, r, imp = v, r2, True
    if not imp: step /= 2
    print(f"{time.time()-t0:.0f}s step={step:.4f} rho={best:.5f}", flush=True)
json.dump({"L": L, "g": g, "edges": e.tolist(), "r": r.tolist(), "rho": best}, open(f"profile_L{L}.json", "w"))
print("FINAL", best, np.round(r, 4).tolist())
