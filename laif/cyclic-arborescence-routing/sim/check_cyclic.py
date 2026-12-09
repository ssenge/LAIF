"""Exhaustive check of Theorem 1 on the decompositions in decompositions.json (Python 3, standard library only).

Each instance is a 6-edge-connected graph with root 0 and six arc-disjoint spanning in-trees (parent maps), ordered
so that the two arcs of an edge lie in cyclically consecutive trees. For every set of at most k - 1 = 5 failed
edges, every source and every start tree, circular routing must reach the root. As a control, the same trees in the
non-cyclic order 0, 3, 1, 4, 2, 5 let some packet loop under at most 5 failed edges.
"""
import itertools, json, os, sys


def delivers(trees, k, d, Fs, src, i0):
    v, i, seen = src, i0, set()
    while v != d:
        if (v, i) in seen:
            return False
        seen.add((v, i))
        w = trees[i][v]
        if frozenset((v, w)) in Fs:
            i = (i + 1) % k
        else:
            v = w
    return True


def failure_sets(edges, k):
    for f in range(k):
        yield from itertools.combinations(edges, f)


def check(inst):
    k, d = inst["k"], inst["root"]
    edges = [tuple(e) for e in inst["edges"]]
    trees = [{int(v): w for v, w in t.items()} for t in inst["trees"]]
    nodes = sorted({x for e in edges for x in e})
    eset = {frozenset(e) for e in edges}
    assert len(trees) == k
    # spanning in-trees on graph edges, arc-disjoint
    for t in trees:
        assert set(t) == set(nodes) - {d}
        assert all(frozenset((v, w)) in eset for v, w in t.items())
        for v in t:
            seen, x = set(), v
            while x != d:
                assert x not in seen, "cycle"
                seen.add(x); x = t[x]
    arcs = [(v, w) for t in trees for v, w in t.items()]
    assert len(arcs) == len(set(arcs)), "arc-disjoint"
    # cyclic adjacency, and the sharing pattern is the whole cycle (not a matching)
    owner = {(v, w): i for i, t in enumerate(trees) for v, w in t.items()}
    pairs = set()
    for (v, w), i in owner.items():
        j = owner.get((w, v))
        if j is not None:
            assert (i - j) % k in (1, k - 1), "not cyclically adjacent"
            pairs.add(frozenset((i, j)))
    assert len(pairs) == k
    # exhaustive delivery check
    runs = 0
    for F in failure_sets(edges, k):
        Fs = {frozenset(e) for e in F}
        for src in nodes:
            if src != d:
                for i0 in range(k):
                    assert delivers(trees, k, d, Fs, src, i0), ("loop", F, src, i0)
                    runs += 1
    # control: a non-cyclic order of the same trees
    shuffled = [trees[o] for o in (0, 3, 1, 4, 2, 5)]
    assert any(not delivers(shuffled, k, d, {frozenset(e) for e in F}, src, i0)
               for F in failure_sets(edges, k) for src in nodes if src != d for i0 in range(k))
    return runs


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    data = json.load(open(os.path.join(here, "decompositions.json")))
    for n, inst in enumerate(data):
        print("instance", n, "edges", len(inst["edges"]), "runs", check(inst), "ok"); sys.stdout.flush()
