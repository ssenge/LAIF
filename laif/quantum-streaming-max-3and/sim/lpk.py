"""Factor-revealing LP for Max-3AND with one- and two-endpoint snapshot coordinates.

Lemma 1 of 2606.05366 (Appendix B), specialised to clauses of exact length 3 with predicate AND:
labels alpha = (sign, bucket); a variable in bucket i is set to 1 with probability r_i;
q(+, i) = r_i, q(-, i) = 1 - r_i.
Score H(a1, a2, a3) = c + sum_j u(a_j) + sum_{j<t} p(a_j, a_t) (symmetric in positions).
(1) H(a) <= q(a1) q(a2) q(a3) for all label triples.
(2) H(a(c)) - rho * o(c) + sum lam_lo g_lo(c) + lam_up g_up(c) >= 0 for every record c.
Pairwise = False drops p (one-endpoint snapshot only, the classical sketching information).
"""
import itertools
import sys
import numpy as np
from scipy.optimize import linprog


K = int(__import__("os").environ.get("KAND", "3"))

def solve(edges, r, pairwise=True, method="highs-ipm"):
    L = len(r)
    labels = [(s, i) for s in (1, -1) for i in range(L)]
    lid = {a: k for k, a in enumerate(labels)}
    nl = len(labels)
    pairs = [(x, y) for x in range(nl) for y in range(x, nl)]
    pid = {pr: k for k, pr in enumerate(pairs)}
    # variable layout: rho, c, u[nl], p[len(pairs)], lam_lo[2L], lam_up[2L]
    nP = len(pairs) if pairwise else 0
    o_c, o_u, o_p = 1, 2, 2 + nl
    o_lo = o_p + nP
    o_up = o_lo + 2 * L
    nv = o_up + 2 * L
    q = lambda a: r[a[1]] if a[0] == 1 else 1 - r[a[1]]

    def hrow(row, trip, sign):
        row[o_c] += sign
        for a in trip:
            row[o_u + lid[a]] += sign
        if pairwise:
            for x, y in itertools.combinations(trip, 2):
                k = pid[tuple(sorted((lid[x], lid[y])))]
                row[o_p + k] += sign

    ri, ci, vals, rhs = [], [], [], []
    nrow = 0

    def hcols(trip):
        out = {o_c: 1.0}
        for a in trip:
            out[o_u + lid[a]] = out.get(o_u + lid[a], 0.0) + 1.0
        if pairwise:
            for x, y in itertools.combinations(trip, 2):
                k = o_p + pid[tuple(sorted((lid[x], lid[y])))]
                out[k] = out.get(k, 0.0) + 1.0
        return out

    def emit(d, b):
        nonlocal nrow
        for k, v in d.items():
            if v != 0.0:
                ri.append(nrow); ci.append(k); vals.append(v)
        rhs.append(b); nrow += 1

    for trip in itertools.combinations_with_replacement(labels, K):
        emit(hcols(trip), float(np.prod([q(a) for a in trip])))
    elems = [(s, i, t) for s in (1, -1) for i in range(L) for t in (0, 1)]
    for rec in itertools.combinations_with_replacement(elems, K):
        d = {k: -v for k, v in hcols([(s, i) for s, i, _ in rec]).items()}
        if all((s == 1 and t == 1) or (s == -1 and t == 0) for s, _, t in rec):
            d[0] = d.get(0, 0.0) + 1.0
        for s, i, t in rec:
            a, b = edges[i], edges[i + 1]
            d[o_lo + 2 * i + t] = d.get(o_lo + 2 * i + t, 0.0) - (a - s)
            d[o_up + 2 * i + t] = d.get(o_up + 2 * i + t, 0.0) - (s - b)
        emit(d, 0.0)
    from scipy.sparse import csr_matrix
    A = csr_matrix((vals, (ri, ci)), shape=(nrow, nv))
    bounds = [(0, 1)] + [(None, None)] * (o_lo - 1) + [(0, None)] * (4 * L)
    cvec = np.zeros(nv)
    cvec[0] = -1.0
    res = linprog(cvec, A_ub=A, b_ub=rhs, bounds=bounds, method=method)
    assert res.status == 0, res.message
    return res.x[0], res


def default_profile(L, shape):
    edges = np.linspace(-1, 1, L + 1)
    mids = (edges[:-1] + edges[1:]) / 2
    r = np.clip(0.5 + shape * mids, 0, 1)
    return edges, r


if __name__ == "__main__":
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    for shape in (0.5, 1.0, 2.0, 5.0):
        e, r = default_profile(L, shape)
        a, _ = solve(e, r, pairwise=False)
        b, _ = solve(e, r, pairwise=True)
        print(f"L={L} shape={shape}: one-endpoint rho={a:.5f}  two-endpoint rho={b:.5f}")
