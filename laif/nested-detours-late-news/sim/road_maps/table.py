"""The numbers of the page from results/: means relative to fixed areas, paired t values, counts."""
import numpy as np
from pathlib import Path


def read(f, key):
    out = {}
    for l in (Path(__file__).parent / "results" / f).read_text().splitlines():
        c = l.split("\t"); out[tuple(c[:key])] = {k: float(v) for k, v in (x.split("=") for x in c if "=" in x)}
    return out


def line(what, a, b):
    d = b - a; act = np.maximum(a, b) > 1e-6 * b.max(); print(f"    against {what}: {100 * (1 - a.mean() / b.mean()):.1f}% lower, t = {d.mean() / (d.std(ddof=1) / len(d) ** .5):.1f}, lower in {(d > 0)[act].sum()} of {act.sum()}")


for net in ("SiouxFalls", "Anaheim"):
    one = list(read(f"single_{net}.txt", 2).values()); sets = read(f"batch_{net}.txt", 3); carried = read(f"carried_{net}.txt", 3); cells = {"1": one}
    for k in sorted(carried): cells.setdefault(k[1], []).append(sets[k] | {"first": carried[k]["notes"], "wait": carried[k]["wait"], "worse": carried[k]["worse"]})
    for k, R in cells.items():
        x = {n: np.array([r[n] for r in R]) for n in R[0]}; print(f"{net}, {k} closed, {len(R)} cases, fixed areas = 100:", {n: round(100 * v.mean() / x["fixed"].mean()) for n, v in x.items() if n not in ("centre", "worse")})
        print("  first informed node, carried news"); [line(n, x["first"], x[n]) for n in ("fixed", "centre_notes", *(("circles",) if k == "1" else ("wait",)))]
        if k != "1": print("    rounds worse than waiting:", int(x["worse"].sum()))
    R = list(read(f"two_rounds_{net}.txt", 2).values()); x = {n: np.array([r[n] for r in R]) for n in R[0]}; print(f"{net}, two roads in different rounds, {len(R)} pairs, ignoring = 1:", {n: round(float(x[n].mean() / x["ignore"].mean()), 3) for n in ("first", "shares", "centre_notes")}, "| below the centre in", int((x["first"] < x["centre_notes"]).sum()), "| above ignoring in", int((x["first"] > x["ignore"]).sum()), "| rounds worse than ignoring", int(x["worse_rounds"].sum()), "of", int(x["rounds"].sum()))
