"""Checks for README.md, Theorem 7: merged circles on random networks with several changes, each node on its own news, against random trees; and the example of part 4."""
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
from check_circles import Net, random_tree
def best(N, I, beta, R, prefer=None):
    key = (tuple(I), beta.round(7).tobytes(), R[I].tobytes())
    if key not in N.memo:
        K, k, B = len(beta), len(I), sp.csr_matrix(N.B[:, I]); x = linprog(np.r_[np.tile(N.c[I], K), np.full(k, N.Lam)], sp.hstack([sp.hstack([sp.eye(k)] * K), -sp.eye(k)]).tocsr(), R[I], sp.hstack([sp.block_diag([B] * K), sp.csr_matrix((K * N.n, k))]).tocsr(), beta.ravel(), method="highs-ds"); assert x.status == 0; N.memo[key] = x.x[:K * k].reshape(K, k), x.fun
    x, f = N.memo[key]
    return prefer[:, I] if prefer is not None and np.allclose(prefer[:, I] @ N.B[:, I].T, beta, atol=1e-7) and N.val(prefer[:, I], I, R) < f + 1e-7 else x
def tree_flow(N, T, t, old, new, F):
    G = np.zeros_like(F)
    def go(T_, beta):
        I, kids = T_; late = N.age(I) > t; x = best(N, I, beta, old if late else new, F if late else None); G[:, I] = x; pos = {a: i for i, a in enumerate(I)}
        for J in kids:
            if len(J[0]) > 1: go(J, x[:, [pos[a] for a in J[0]]] @ N.B[:, J[0]].T)
    go(T, N.b); return G
def groups(N, E, r):
    """Groups of radius r of the changed roads E: list of (changed roads, nodes, roads)."""
    out = []
    for e in E:
        S, U, V = {e}, set(N.circle(e, r)), None; V = {v for a in U for v in N.ro[a]}
        for g in [g for g in out if g[1] & V]: out.remove(g); S |= g[0]; V |= g[1]; U |= g[2]
        out.append((S, V, U))
    return out
def wait(N, V, r):
    """Largest number of hops from a node of the group to the start of a road whose circle of radius r has a node in common with it."""
    key = (frozenset(V), r)
    if key not in N.memo: N.memo[key] = max(N.D[v, N.ro[a][0]] for v in V for a in range(N.m) if V & {x for b in N.circle(a, r) for x in N.ro[b]})
    return N.memo[key]
def merged(N, E, t, new, F):
    """Each node finds its largest ready group from the changes it has heard of; all of them must agree."""
    mine, G = {}, F.copy()
    for v in range(N.n):
        heard = [e for e in E if N.D[v, N.ro[e][0]] <= t]; mine[v] = None
        for r in range(1, int(N.D.max()) + 1):
            for S, V, U in groups(N, heard, r):
                if v in V and t >= wait(N, V, r): assert wait(N, V, r) <= (2 * len(S) + 1) * r; mine[v] = (frozenset(V), frozenset(U), frozenset(S))
    for v, g in mine.items():
        assert g is None or all(mine[u] == g for u in g[0]), "nodes of a group disagree"
    used = {g for g in mine.values() if g}; assert sum(len(g[0]) for g in used) == len(set().union(*(g[0] for g in used))) if used else True
    for V, U, S in used: assert all(N.D[v, N.ro[e][0]] <= t for v in V for e in S), 'used before heard'; assert S == frozenset(e for e in E if e in U); U = sorted(U); G[:, U] = best(N, U, F[:, U] @ N.B[:, U].T, new)
    return G
def local(N, E, t, new, F):
    """The strongest local rule: best flow that agrees with F outside the circles of radius t."""
    G = F.copy()
    for S, V, U in groups(N, E, t) if t else []: U = sorted(U); G[:, U] = best(N, U, F[:, U] @ N.B[:, U].T, new)
    return G
def random_networks():
    r = np.random.default_rng(8); q, sizes, sharp, apart, touch, less = [], [], [], 0, 0, 0
    for case in range(16):
        n = int(r.integers(8, 13)) if case < 10 else 20; e = {(i, (i + 1) % n) for i in range(n)} | {((i + 1) % n, i) for i in range(n)}
        while len(e) < 3 * n: a, b = map(int, r.integers(0, n, 2)); e |= {(a, b)} if a != b and min((a - b) % n, (b - a) % n) <= 2 else set()
        ro = sorted(e); ro += [ro[int(r.integers(len(ro)))]]; dem = np.zeros((2, n)); p = r.permutation(n)
        if case >= 10: p[:4] = 0, n // 2 - 3, n // 2 + 1, n - 3  # long rings with two trips far apart
        dem[0, p[0]], dem[0, p[1]] = 2, -2; dem[1, p[2]], dem[1, p[3]] = 1.5, -1.5; N = Net(n, ro, r.uniform(1, 2, len(ro)), r.uniform(1, 2.5, len(ro)), dem, 9.); al = list(range(N.m)); m = 2 + case % 2 * (case < 10)
        old = N.C.copy(); old[r.integers(N.m)] = 0; F = best(N, al, N.b, old); load = F.sum(0) + .3 * r.random(N.m); E = [int(a) for a in np.argsort(-load)[:m]] if case < 10 else [int(np.argmax(F[k] + .3 * r.random(N.m))) for k in (0, 1)]
        new = old.copy(); new[E] = np.where(old[E] > 0, 0, N.C[E]); opt = N.val(best(N, al, N.b, new), al, new); D = N.D.max() + 1; M = [N.val(merged(N, E, t, new, F), al, new) - opt for t in range(D + 1)]; assert M[-1] < 1e-6
        X = [N.val(local(N, E, t, new, F), al, new) - opt for t in range(D + 1)]; assert all(M[t] <= X[t // (2 * m + 1)] + 1e-6 for t in range(D + 1)); sharp.append(max([sum(M) / sum(X)] if sum(X) > 1e-6 else [1])); r0 = next(t for t in range(1, D + 1) if X[t] < 1e-6); m0 = max(len(g[0]) for g in groups(N, E, r0)); less += m0 < m
        assert all(M[t] <= X[t // (2 * m0 + 1)] + 1e-6 for t in range(D + 1)) and sum(M) <= (2 * m0 + 1) * sum(X) + 1e-6
        for _ in range(3):
            T = random_tree(N, r); L = [N.val(tree_flow(N, T, t, old, new, F), al, new) - opt for t in range(D + 1)]; assert L[-1] < 1e-6
            assert all(M[t] <= L[t // (2 * m + 1)] + 1e-6 for t in range(len(M)))
            if sum(L) > 1e-6: q.append(sum(M) / sum(L)); sizes.append(case >= 10)
            for t in range(1, D + 1):
                g = groups(N, E, t)
                if len(g) == m:  # part 3
                    G = F.copy()
                    for S, V, U in g: U = sorted(U); G[:, U] = best(N, U, F[:, U] @ N.B[:, U].T, new)
                    apart += 1; assert N.val(G, al, new) - opt <= L[t] + 1e-6 and X[t] <= L[t] + 1e-6
                else: touch += 1
    q, sizes = np.array(q), np.array(sizes); assert apart > 0
    for k, name in ((0, "small networks, 2 or 3 changes"), (1, "long rings, 2 changes far apart")): print(f"{name}: all nodes of a group agree, bound holds in every round; loss of merged circles / tree between {q[sizes == k].min():.2f} and {q[sizes == k].max():.2f}, mean {q[sizes == k].mean():.2f}")
    print(f"circles apart in {apart} rounds, touching in {touch}; against the strongest local rule at most {max(sharp):.2f} times; {less} cases with fewer changes per group than in all")
def example():
    for k, Lam in ((3, 8.), (5, 8.), (7, 3.)):
        a, b, p, q = (lambda i: i - 1), (lambda i: k + i - 1), (lambda i: 2 * k + i), (lambda i: 3 * k + 1 + i); n = 4 * k + 2; z = [(a(i), b(i)) for i in range(1, k + 1)]; s = [(p(i), q(i)) for i in range(k + 1)]; ro = z + s + [(a(i), p(i - 1)) for i in range(1, k + 1)] + [(a(i), p(i)) for i in range(1, k + 1)] + [(q(i - 1), b(i)) for i in range(1, k + 1)] + [(q(i), b(i)) for i in range(1, k + 1)]
        dem = np.zeros((k, n))
        for i in range(k): dem[i, a(i + 1)], dem[i, b(i + 1)] = 1, -1
        N = Net(n, ro, [1.] * len(ro), [1.] * len(ro), dem, Lam); al = list(range(N.m)); ix = {e: i for i, e in enumerate(ro)}; F = best(N, al, N.b, N.C); mid = (k + 1) // 2; assert N.D[a(mid), p(0)] == N.D[a(mid), p(k)] == k; news = []
        for shut, d in ((0, 0), (k, 1)):
            new = N.C.copy(); new[:k] = 0; new[ix[p(shut), q(shut)]] = 0; news.append(new); assert abs(N.val(best(N, al, N.b, new), al, new) - 3 * k) < 1e-6
            reg = [sorted([ix[a(i), b(i)], ix[a(i), p(i - d)], ix[p(i - d), q(i - d)], ix[q(i - d), b(i)]]) for i in range(1, k + 1)]; T = (al, [(I, [([e], []) for e in I]) for I in reg] + [([e], []) for e in al if not any(e in I for I in reg)]); assert all(N.age(I) == 2 for I in reg)
            assert max(N.val(tree_flow(N, T, t, N.C, new, F), al, new) for t in range(2, k)) < 3 * k + 1e-6
        for shut in (0, 1):  # part 5, and the split half and half
            E = list(range(k)) + [ix[p(shut * k), q(shut * k)]]; M = [N.val(merged(N, E, t, news[shut], F), al, news[shut]) - 3 * k for t in range(2 * k + 3)]; assert np.allclose(M[:2 * k + 1], k * (Lam - 2)); H = np.zeros_like(F)
            for i in range(1, k + 1): H[i - 1, [ix[e] for d in (0, 1) for e in ((a(i), p(i - d)), (p(i - d), q(i - d)), (q(i - d), b(i)))]] = .5
            assert abs(N.val(H, al, news[shut]) - 3 * k - Lam / 2) < 1e-6; ratio = sum(M) / (2 * k * (Lam - 2)); assert ratio >= k + .5 - 1e-6
        K, m = k, N.m; one = sp.hstack([sp.block_diag([sp.csr_matrix(N.B)] * K), sp.csr_matrix((K * n, m))]); cap = sp.hstack([sp.hstack([sp.eye(m)] * K), -sp.eye(m)]); c = np.r_[np.tile(N.c, K), np.full(m, Lam)]; tie = sp.lil_matrix((3, 2 * len(c)))
        for j, e in enumerate([(a(mid), b(mid)), (a(mid), p(mid - 1)), (a(mid), p(mid))]): tie[j, (mid - 1) * m + ix[e]] = 1; tie[j, len(c) + (mid - 1) * m + ix[e]] = -1  # same split at the middle node in both cases, all others may know the case
        x = linprog(np.r_[c, c], sp.block_diag([cap, cap]).tocsr(), np.r_[news[0], news[1]], sp.vstack([sp.block_diag([one, one]), tie]).tocsr(), np.r_[N.b.ravel(), N.b.ravel(), np.zeros(3)], method="highs-ds"); assert x.status == 0 and x.fun - 6 * k >= Lam - 2 - 1e-6
        print(f"example with N = {k}, Lam = {Lam:g}: least excess of both cases together {x.fun - 6 * k:.3f} per round, claimed at least {Lam - 2:g}; one tree in each case has none from round 2 on; merged circles lose {ratio:.1f} times as much as this tree")
if __name__ == "__main__": random_networks(); example()
