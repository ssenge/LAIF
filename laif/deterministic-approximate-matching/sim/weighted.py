"""Checks the weighted reduction with a worst-case c-approximate cardinality oracle.

For random small graphs, every weight class gets the worst matching (smallest true weight)
among those with at least nu/c edges. The class combination must give weight >= OPT/(10c),
and the gain iteration must give w(M_t) >= OPT/2 * (1 - (1 - 1/(5c))^t).
"""
import itertools, math, random
import networkx as nx

C = 12  # factor of the cardinality oracle

def matchings(edges):
    out = [()]
    def rec(i, cur, used):
        if i == len(edges):
            return
        for j in range(i, len(edges)):
            u, v = edges[j]
            if u not in used and v not in used:
                m = cur + (edges[j],)
                out.append(m)
                rec(j + 1, m, used | {u, v})
    rec(0, (), frozenset())
    return out

def worst_oracle(edges, w):
    """A c-approximate matching of the edge set with the least total true weight."""
    if not edges:
        return ()
    ms = matchings(edges)
    nu = max(len(m) for m in ms)
    need = math.ceil(nu / C)
    return min((m for m in ms if len(m) >= need), key=lambda m: sum(w[e] for e in m))

def class_combination(edges, w):
    """The weight-class step: rounded classes, oracle per class, keep edges with no higher incident J edge."""
    cls = {}
    for e in edges:
        if w[e] > 0:
            cls.setdefault(math.floor(math.log(w[e], 5) + 1e-12), []).append(e)
    J = {e: i for i, es in cls.items() for e in worst_oracle(es, w)}
    M = [e for e, i in J.items() if not any(j > i and set(e) & set(f) for f, j in J.items())]
    assert all(not (set(a) & set(b)) for a, b in itertools.combinations(M, 2))
    return M

def opt(edges, w):
    G = nx.Graph()
    for e in edges:
        G.add_edge(*e, weight=w[e])
    return sum(w[tuple(sorted(e))] for e in nx.max_weight_matching(G))

random.seed(1)
checked = 0
for trial in range(400):
    n = random.randint(2, 8)
    edges = [e for e in itertools.combinations(range(n), 2) if random.random() < 0.5]
    w = {e: random.choice([random.uniform(0.1, 1), random.uniform(1, 30), random.uniform(30, 900)]) for e in edges}
    OPT = opt(edges, w)
    M = class_combination(edges, w)
    assert sum(w[e] for e in M) >= OPT / (10 * C) - 1e-9
    # gain iteration
    Mt = []
    for t in range(1, 8):
        g = {e: max(0.0, w[e] - sum(w[f] for f in Mt if set(e) & set(f))) for e in edges}
        A = class_combination([e for e in edges if g[e] > 0], g)
        Mt = [f for f in Mt if not any(set(f) & set(a) for a in A)] + A
        assert all(not (set(a) & set(b)) for a, b in itertools.combinations(Mt, 2))
        assert sum(w[e] for e in Mt) >= OPT / 2 * (1 - (1 - 1 / (5 * C)) ** t) - 1e-9
    checked += 1

# t for a (2 + eps)-approximation
for eps in [1, 0.5, 0.1, 1e-3]:
    t = math.ceil(5 * C * math.log((2 + eps) / eps))
    assert 1 - (1 - 1 / (5 * C)) ** t >= 2 / (2 + eps)
print(f"ok: {checked} graphs, class step >= OPT/{10*C}, gain step bound holds, t = O(log(1/eps))")
