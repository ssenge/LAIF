"""Check the block choice of Theorem 5 (three-registers.md, Section 8) on random cases.

A process is a triple (id, first component, second component or None). Which component supplies the winner
of a clean block, which side of a five-process block has three writers, and which processes are used are
chosen at random or by a fixed rule. The script checks that all candidates exist, that all five-process blocks
use one pair, that at most nine processes are discarded and that 5D - 2n >= -18.
"""
import random

def pick(rng, pool, m):
    c = rng.sample(pool, m)
    return c

def run(procs, imm, rng, bias):
    free = {c: [p for p in procs if p[1] == c] for c in range(3)}
    out = imm; used = imm; disc = 0; pairs = []; clean = 0
    def take_clean(cands):               # cands: component -> two candidates
        nonlocal clean
        w = rng.randrange(3) if bias is None else bias(cands)
        chosen = [cands[c][0] for c in range(3)] + [cands[w][1]]
        assert len({p[0] for p in chosen}) == 4
        clean += 1
        return chosen
    while all(len(free[c]) >= 2 for c in range(3)):
        for p in take_clean({c: pick(rng, free[c], 2) for c in range(3)}): free[p[1]].remove(p)
    C = min(range(3), key=lambda c: len(free[c])); assert len(free[C]) <= 1
    disc += len(free[C]); A, B = [c for c in range(3) if c != C]
    prov = []
    while len(free[A]) >= 3 and len(free[B]) >= 3:
        ka = rng.choice((2, 3))
        blk = pick(rng, free[A], ka) + pick(rng, free[B], 5 - ka)
        for p in blk: free[p[1]].remove(p)
        prov.append(blk)
    if len(free[B]) > 2: A, B = B, A
    assert len(free[B]) <= 2
    cls = lambda t: [p for p in free[A] if p[2] == t]
    while len(cls(C)) >= 2 and len(free[A]) >= 4:
        if len(free[B]) <= 1:
            if not prov: break
            for p in prov.pop(rng.randrange(len(prov))): free[p[1]].append(p)
        assert 2 <= len(free[B]) <= 4
        cc = pick(rng, cls(C), 2)
        aa = pick(rng, [p for p in free[A] if p not in cc], 2)
        for p in take_clean({C: cc, A: aa, B: pick(rng, free[B], 2)}): free[p[1]].remove(p)
    assert len(free[B]) <= 3; disc += len(free[B])
    if prov:
        pairs += [frozenset((A, B))] * len(prov)
        if len(free[A]) <= 3: disc += len(free[A])
        else:
            assert len(cls(C)) <= 1
            out += len(cls(None)); used += len(cls(None))
            q, r = divmod(len(cls(B)), 5); disc += len(cls(C)) + r; pairs += [frozenset((A, B))] * q
    else:
        out += len(cls(None)); used += len(cls(None))
        U, V = cls(B), cls(C)
        while len(U) >= 2 and len(V) >= 2 and len(U) + len(V) >= 6:
            bb = pick(rng, U, 2); cc = pick(rng, V, 2)
            aa = pick(rng, [p for p in U + V if p not in bb + cc], 2)
            for p in take_clean({A: aa, B: bb, C: cc}): (U if p in U else V).remove(p)
        if len(U) + len(V) <= 5: disc += len(U) + len(V)
        else:
            s, l, t = (U, V, C) if len(U) <= len(V) else (V, U, B)
            assert len(s) <= 1
            q, r = divmod(len(l), 5); disc += len(s) + r; pairs += [frozenset((A, t))] * q
    f = len(pairs); n = len(procs) + imm
    assert len(set(pairs)) <= 1 and disc <= 9
    assert n == 5 * f + 4 * clean + used + disc
    D = 2 * f + 2 * clean + out
    assert 5 * D - 2 * n >= -18
    return 5 * D - 2 * n

def main():
    rng = random.Random(1); worst = 99; types = [(c, s) for c in range(3) for s in (None, 0, 1, 2) if s != c]
    small = lambda c: min(range(3), key=lambda i: c[i][0][0])
    N = 200000
    for i in range(N):
        w = [rng.choice((0, 0, 1, 3, 10)) for _ in types]
        if not any(w): continue
        n = rng.randrange(1, 70)
        procs = [(j, *t) for j, t in enumerate(rng.choices(types, w, k=n))]
        worst = min(worst, run(procs, rng.choice((0, 0, 1)), rng, None if i % 2 else small))
    print("cases", N, "minimum of 5D-2n:", worst)
    need = lambda k: (5 * k + 19 + 1) // 2
    assert all(need(k) <= 3 * k for k in range(19, 5000)) and not any(need(k) <= 3 * k for k in range(1, 19))
    print("Theorem 5 improves n >= 3k+1 exactly for k >= 19")
main()
