"""Small-error weights per mode: regret ~ w_plan(rho) d^2, H-step error ~ w_H(rho) d^2. Ratio range over rho."""
import numpy as np, importlib.util, sys
spec = importlib.util.spec_from_file_location('p', 'proxy.py'); p = importlib.util.module_from_spec(spec)
src = open('proxy.py').read(); src = src[:src.index('vst = v')]; exec(src, p.__dict__)
d = 1e-4
rhos = np.linspace(0.0, 0.995, 200)
for P_ in [4, 12, 30]:
    p.P = P_
    wp = np.array([p.regret(r, r + d) / d ** 2 for r in rhos])
    for v in [1.0]:
        w1 = np.array([p.hstep(r, r + d, v, 1) / d ** 2 for r in rhos])
        wH = np.array([p.hstep(r, r + d, v, P_) / d ** 2 for r in rhos])
        q1, qH = wp / w1, wp / wH
        assert qH.max() / qH.min() < q1.max() / q1.min()
        print('P %2d  plan/one-step ratio %.3g..%.3g (spread %.0f) | plan/P-step ratio %.3g..%.3g (spread %.1f)' %
              (P_, q1.min(), q1.max(), q1.max() / q1.min(), qH.min(), qH.max(), qH.max() / qH.min()))
