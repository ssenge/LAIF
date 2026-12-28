"""Evaluates results.jsonl by a rule fixed before the first run. Refuses to run before all 20 runs are there.  python analyse.py
python analyse.py interim: the one interim look after seeds 0 to 2, descriptive, without a verdict."""
import json
import os
import sys

import numpy as np
from scipy.stats import t as student

HERE = os.path.dirname(os.path.abspath(__file__))


def interval(d):
    d = np.asarray(d)
    h = student.ppf(0.975, len(d) - 1) * d.std(ddof=1) / np.sqrt(len(d))
    return d.mean(), d.mean() - h, d.mean() + h


def verdict(lo, hi):
    return "holds" if lo > 0 else "does not hold" if hi < 0 else "undecided"


assert verdict(0.1, 1) == "holds" and verdict(-1, -0.1) == "does not hold" and verdict(-1, 1) == "undecided"
assert np.allclose(interval([1, 2, 3]), (2, 2 - 4.302653 / 3 ** 0.5, 2 + 4.302653 / 3 ** 0.5), atol=1e-5)

if __name__ == "__main__":
    interim = sys.argv[1:] == ["interim"]
    seeds = range(3) if interim else range(10)
    runs = {(r["arm"], r["seed"]): r for r in map(json.loads, open(os.path.join(HERE, "results.jsonl")))}
    assert set(runs) == {(a, s) for a in ("learned", "fixed") for s in seeds}, "not exactly the planned runs"
    acc = {}
    for (arm, seed), r in runs.items():
        val, test = np.array(r["val"]), 100 * np.array(r["test"])
        assert len(val) == len(test) == 150
        acc[arm, seed] = {"held-out": test[val.argmax()], "test": test.max(), "last": test[-1]}
    gain = {}
    for rule in ("held-out", "test", "last"):
        for arm in ("learned", "fixed"):
            print(f"{rule:9} {arm:8} %.2f [%.2f, %.2f]" % interval([acc[arm, s][rule] for s in seeds]))
        gain[rule] = np.array([acc["learned", s][rule] - acc["fixed", s][rule] for s in seeds])
        print(f"{rule:9} gain     %.2f [%.2f, %.2f]" % interval(gain[rule]))
    if interim:
        sys.exit("INTERIM, descriptive: 3 of 10 seeds, no verdict")
    print("PRIMARY (gain, epoch from held-out speakers):", verdict(*interval(gain["held-out"])[1:]))
    print("effect of the choice on the gain: %.2f [%.2f, %.2f]" % interval(gain["test"] - gain["held-out"]))
