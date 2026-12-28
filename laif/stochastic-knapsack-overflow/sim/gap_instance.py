"""PROOF.md, Section 11: value of the written policy and of all 63 fixed sets, exact. Optimality of the policy: compared with the dynamic program in exact_gap.py."""
from fractions import Fraction as F
from exact_gap import adapt, alg, inst, norm, phi1

def rule(S, u):                              # S: inserted items, u: used size in twelfths; returns the next item or None (stop)
    if not S: return 1
    if S == {1}: return {0: 3, 1: 2}.get(u)
    if S == {1, 3}: return 2 if u <= 1 else None
    if S == {1, 2} and u == 9: return 4
    for i, lo, hi in ((6, 0, 2), (4, 3, 4), (5, 5, 7)):
        if lo <= u <= hi and i not in S: return i
def value(items, S=frozenset(), u=0, tab=None):
    i = rule(S, u); v = sum((items[j - 1][0] for j in S), F(0))
    if i: v = sum((p * value(items, S | {i}, u + s, tab) for s, p in items[i - 1][1].items() if u + s <= 12), F(0))
    if tab is not None: tab[tuple(sorted(S)), u] = (i, v)
    return v
def fixed(items, S):                         # expected value of inserting the whole set S
    law = {0: F(1)}
    for i in S:
        new = {}
        for a, q in law.items():
            for s, p in items[i - 1][1].items():
                if a + s <= 12: new[a + s] = new.get(a + s, 0) + q * p
        law = new
    return sum(items[i - 1][0] for i in S) * sum(law.values())
simple = [norm(F(3, 4), {0: 6, 1: 6, 12: 8}), norm(F(1, 2), {1: 13, 3: 1, 11: 6}), norm(F(3, 4), {0: 1, 1: 11, 12: 8}),
          norm(F(1, 2), {3: 15, 8: 5}), norm(F(2, 5), {5: 1}), norm(F(1, 2), {2: 14, 10: 6})]
for items, A, B, low in ((simple, F(39123, 25000), F(3, 4), F(2086, 1000)),
                         (inst, F(1471471242477632068566971, 946969696875 * 10**12), F(93182965317, 126262626250), F(2105, 1000))):
    tab = {}; assert value(items, tab=tab) == adapt(items, 12) == A and alg(items, 12) == B and A / B > low
    print("\nADAPT", A, "ALG", B, "ratio", A / B, float(A / B), "Phi", float(phi1(items, 12)))
    for (S, u), (i, v) in sorted(tab.items(), key=lambda t: (len(t[0][0]), t[0])):
        if i: print("  ", S, u, "insert", i, v if items is simple else "%.6f" % v)
    sets = sorted((tuple(i + 1 for i in range(6) if m >> i & 1) for m in range(1, 64)), key=lambda s: (len(s), s))
    assert max(fixed(items, s) for s in sets) == B
    print("; ".join("".join(map(str, s)) + " %.6f" % fixed(items, s) for s in sets))
