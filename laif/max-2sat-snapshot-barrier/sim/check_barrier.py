"""Exact checks for the base instance of the snapshot barrier (sim/instance.json).
Clause format: [variables], [negated flags (1 = negated literal)], integer weight. Checks:
(a) variables in one class have identical rich views (unit weight by sign; 2-clause weight by own sign and
    partner sign), hence identical weighted bias for every length weighting;
(b) OPT = total weight, by enumeration of all 2^7 assignments;
(c) the maximum over [0,1]^3 of the expected weight E(r) under rounding each variable of class c to true with
    probability r_c, computed exactly face by face (E has total degree 2), equals c * OPT with the stated c < 3/4.
Usage: python -I check_barrier.py instance.json"""
import itertools, json, sys
from collections import Counter
import sympy as sp
d = json.load(open(sys.argv[1])); cls = d["cls"]; n = len(cls); K = max(cls) + 1
C = [(tuple(S), tuple(s), w) for S, s, w in d["clauses"]]
assert all(len(set(S)) == len(S) for S, _, _ in C)
def view(v):
    r = Counter()
    for S, s, w in C:
        for j, u in enumerate(S):
            if u == v:
                r[(len(S), s[j]) + ((s[1 - j],) if len(S) == 2 else ())] += w
    return r
for a, b in itertools.combinations(range(n), 2):
    if cls[a] == cls[b]:
        assert view(a) == view(b), (a, b)
W = sum(w for *_, w in C)
sat = lambda x: sum(w for S, s, w in C if any(x[u] != s[j] for j, u in enumerate(S)))   # literal true iff x != negated flag
OPT = max(sat(x) for x in itertools.product((0, 1), repeat=n))
assert OPT == W == d["OPT"]
r = sp.symbols(f"r0:{K}")
E = sp.expand(sum(w * (1 - sp.prod([(r[cls[u]] if s[j] else 1 - r[cls[u]]) for j, u in enumerate(S)])) for S, s, w in C))
assert sp.Poly(E, *r).total_degree() <= 2
best = None
for fix in itertools.product((None, 0, 1), repeat=K):
    f = E.subs({r[i]: v for i, v in enumerate(fix) if v is not None}); free = [r[i] for i, v in enumerate(fix) if v is None]
    for so in (sp.solve([sp.diff(f, x) for x in free], free, dict=True) if free else [{}]):
        if len(so) == len(free) and all(0 <= so[x] <= 1 for x in free):      # faces with a line of critical points: max on their boundary
            val = f.subs(so); best = val if best is None or val > best else best
c = best / OPT
assert c == sp.Rational(d["ratio"]) and c < sp.Rational(3, 4) and c < sp.Rational(74763, 100000)
print(f"classes {cls}; views equal; OPT = W = {W}; max E / OPT = {c} = {sp.N(c, 12)} < 0.74763 < 3/4")
