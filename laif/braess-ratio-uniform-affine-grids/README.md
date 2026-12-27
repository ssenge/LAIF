# The Braess ratio of uniform affine grids tends to 1

## Result

| Problem | Previous best bound | Our bound | Status |
|---|---|---|---|
| Braess ratio B(m,n) of the directed m × n grid with equal affine latencies ax + b on all grid arcs, one added arc (the chord) of any latency, corner to corner demand: an upper bound that decreases with the grid size, and the existence of a maximizing grid | B(m,n) ≤ 1 + 1/(ν + 2√ν), ν = (m+n)/(max(m,n) − 1), which tends to 1.207 on squares and to 4/3 on thin grids ([1], Theorem 4.1); whether the supremum over grids is attained is open in [1] | B(m,n) ≤ 1 + 11.32 / max(ln(m+n+1), (m+n)/(min(m,n)+1)). So B(m,n) → 1 as m + n → ∞, and the supremum over all grids is attained on a finite grid. The bound is smaller than the one of [1] only for very large grids (m+n above about e^54.7 on near squares). Also B(1,n) = 1 for all n | Proof.paper |
| Exact values of B(m,n) for small grids | B(m,n) = 1 for all squares with m = n ≤ 6 and the proportion of paradox chords for grids up to 100 × 100 ([1]) | Exact rational values of B(m,n) for the grids in `sim/exact_table.txt` (all k × k up to k = 8, 2 × n and 3 × n up to n = 10, and others); the largest is B(3,6) = 1 + 21579249/3035389607 ≈ 1.0071092. Whether 3 × 6 is the global maximum stays open | Empirical.exhaustive |

The exact value of the supremum of B over all grids is not determined here. Our bound reduces it to a finite check, but the size of that check is far beyond what can be run.

## Model

For m, n ≥ 1 let G be the directed grid with nodes (i,j), 0 ≤ i ≤ m, 0 ≤ j ≤ n and arcs (i,j) → (i,j+1) and (i,j) → (i+1,j). Every arc has the latency ℓ(x) = ax + b with a > 0 and b ≥ 0. A flow of value r > 0 goes from s = (0,0) to t = (m,n) (non-atomic, Wardrop equilibrium). One extra arc u → v, the chord, is added between two nodes. It has an arbitrary non-decreasing continuous latency, in particular cx + d with c, d ≥ 0. Let T0 and T1 be the equilibrium cost of one unit of flow before and after adding the chord. The Braess ratio of the grid is

B(m,n) = sup of T1/T0 over all chords, a, b and r.

B(m,n) ≥ 1 always, since a chord with huge latency is not used. The setting is the one of [1]. Write N = m + n and level(i,j) = i + j.

## Notation

Let x0 be the equilibrium flow without the chord. With a = r = 1 (see Step 0), x0 is the unit electrical current of the grid with unit resistors, directed from s to t. Write φ for its potential, R = φ(s) − φ(t) for the effective resistance between s and t, and for a pair of nodes u, v

- α(u,v) = φ(v) − φ(u),
- ρ(u,v) = effective resistance between u and v in the grid with unit resistors,
- D(u,v) = level(v) − level(u), ν = N/D.

## Theorem 1

For all m, n ≥ 1: B(m,n) ≤ 1 + 5.66/R ≤ 1 + 11.32 / max(ln(N+1), N/(min(m,n)+1)).

In particular B(m,n) → 1 whenever m + n → ∞ (on squares, at fixed width, and on every other sequence of grids). Since B(2,3) > 1 and only finitely many grids can exceed any fixed value above 1, the supremum of B over all grids is a maximum attained by a finite grid.

### Step 0: normalisation

Dividing flows by r and latencies by ar leaves T1/T0 unchanged and gives a = 1, r = 1 and b replaced by β = b/(ar) ≥ 0. (For a = 0 the ratio is trivially at most 1.) Let E(x) be the sum of x_e² over the grid arcs. A "grid flow with chord flow y" is x ≥ 0 on the grid arcs whose divergence is (δ_s − δ_t) − y(δ_u − δ_v), with 0 ≤ y ≤ 1.

### Step 1: the potential decreases along every arc

Let V(i,j) = φ(i,j) − φ(i+1,j) for 0 ≤ i ≤ m−1, 0 ≤ j ≤ n, with V = 0 for i = −1 and i = m, and H(i,j) = φ(i,j) − φ(i,j+1) with H = 0 for j = −1 and j = n. Kirchhoff's law at a node reads V(i,j) − V(i−1,j) + H(i,j) − H(i,j−1) = δ_s − δ_t. Subtracting the law at (i+1,j) from the law at (i,j) and using H(i,j) − H(i+1,j) = V(i,j) − V(i,j+1) gives

L_V V = δ_(0,0) + δ_(m−1,n),

where L_V is the grid Laplacian on rows 0..m−1 and columns 0..n, with zero boundary values at the rows −1 and m and reflecting columns. L_V is an irreducible nonsingular M-matrix, so V > 0 everywhere. By transposition H > 0 as well, with L_H H = δ_(0,0) + δ_(m,n−1) on rows 0..m (reflecting) and columns 0..n−1 (zero boundary values at the columns −1 and n).

So the drop of φ along every arc is positive, x0(e) is that drop, and every s-t path has cost R + Nβ under x0. Hence x0 is the equilibrium without the chord, T0 = R + Nβ, and E(x0) = R.

### Step 2: an upper bound for each chord

Let (x1, y) be an equilibrium with the chord: x1 the flow on the grid arcs, y the chord flow, ℓ1 the chord latency at equilibrium, and z = βD − ℓ1 ≤ βD. Flow cycles have positive latency, so there are none, and y ≤ 1. Counting levels, the sum of x1 over all arcs is N − Dy. Put c1 = T1 − Nβ. Then

(2.1) c1 = E(x1) − yz.

T1 is at most the latency of every grid path under x1. Averaging over a path decomposition of x0 and summing by parts with the divergence of x1,

(2.2) c1 ≤ Σ x0·x1 = R − y(φ(u) − φ(v)) = R + αy.

*Case D ≤ 0.* Then z ≤ 0. The equilibrium (x1, y) minimises E(x)/2 − zy over all grid flows with chord flow y (with z held fixed; the equilibrium conditions are the optimality conditions of this convex problem). Comparing with (x0, 0) gives E(x1)/2 − zy ≤ R/2, so c1 = 2(E(x1)/2 − zy) + zy ≤ R and T1 ≤ T0.

*Case α ≤ 0.* By (2.2), T1 ≤ T0.

*Case D > 0 and α > 0.* Let h be the electrical unit flow from v to u (divergence δ_v − δ_u), so E(h) = ρ and ⟨x0, h⟩ = φ(v) − φ(u) = α. The flow x1 has the divergence of x0 + yh, which is an electrical flow, so Thomson's principle gives E(x1) ≥ E(x0 + yh) = R + 2αy + ρy². With (2.1) and (2.2), yz = E(x1) − c1 ≥ αy + ρy², so z ≥ α + ρy when y > 0 (for y = 0 the ratio is at most 1). Since β ≥ z/D,

(2.3) T1/T0 − 1 = (c1 − R)/(R + Nβ) ≤ αy / (R + ν(α + ρy)) ≤ α / (R + ν(α + ρ)) ≤ α/R.

This holds for every chord latency, because only ℓ1 at equilibrium enters.

### Step 3: a lower bound on R

Between the levels k and k+1 there are at most 2 min(k+1, N−k, p+1) arcs, p = min(m,n), and the flow across the cut is 1. By Cauchy-Schwarz,

R = E(x0) ≥ Σ_{k=0}^{N−1} 1/(2 min(k+1, N−k, p+1)) ≥ max( (1/2) Σ_{k=1}^{N} 1/k , N/(2(p+1)) ) ≥ (1/2) max( ln(N+1), N/(p+1) ).

### Step 4: α is bounded by a constant

*Reduction to one level.* Let D(u,v) > 0 and α > 0 with u = (i,j), v = (k,l). By Step 1 we cannot have both k ≥ i and l ≥ j (φ would decrease along a monotone path, so α < 0), and since D > 0 we cannot have both k ≤ i and l ≤ j. By transposition (the bounds below do not depend on m and n) we may take k > i and l < j. Put g = j − l; D > 0 gives k − i > g. The node v' = (i+g, l) lies on the level of u and above v, so φ(v) < φ(v') and α < φ(v') − φ(u). Walk from v' to u by the steps (r+1,c) → (r,c+1). Since φ(r+1,c) − φ(r,c+1) = H(r,c) − V(r,c) < H(r,c), we get

α < Σ H(r, K−r) over g distinct rows r, where K = i + l + g − 1.

*Pointwise bound on H.* By Step 1, H(r,c) = G(r,c) + G(m−r, n−1−c), where L_H G = δ_(0,0) (rotation symmetry).

(a) G(r,c) ≤ 1/(r+1). The row differences w = G(r,c) − G(r+1,c) satisfy, as in Step 1, a Laplace equation with zero boundary values on all sides and right side δ_(0,0) ≥ 0, so w ≥ 0 and G decreases in r. Summing L_H G = δ_(0,0) over the rows, S(c) = Σ_r G(r,c) solves the one-dimensional problem with zeros at −1 and n and a unit source at 0, so S(c) = (n−c)/(n+1) ≤ 1. Hence (r+1)G(r,c) ≤ 1.

(b) G(r,c) ≤ 1/(m+1) + (2/κ)/(c+1), where κ = 2 asinh(1) = 1.7627... and 2/κ < 1.1347. Expand in the row modes cos(πq(r+1/2)/(m+1)), q = 0..m, with squared norms m+1 (q = 0) and (m+1)/2. Mode q contributes at most (2/(m+1)) g_q(c) in absolute value (for q = 0 it is S(c)/(m+1)), where g_q(c) = sinh((n−c)μ)/sinh((n+1)μ) ≤ exp(−(c+1)μ) and sinh(μ/2) = sin(πq/(2(m+1))) ≥ q/(m+1). Since asinh is concave on [0,1] and asinh 0 = 0, μ ≥ 2 asinh(q/(m+1)) ≥ κq/(m+1). Then

Σ_{q≥1} (2/(m+1)) exp(−κq(c+1)/(m+1)) ≤ (2/(m+1)) / (exp(κ(c+1)/(m+1)) − 1) ≤ (2/κ)/(c+1).

*Sum along the level.* Sum G(r, K−r) over 0 ≤ r ≤ min(m,K). For the rows r ≤ K/2 there are at most m+1 of them and c+1 = K−r+1 ≥ K/2+1, so by (b) their sum is at most 1 + 1.1347. For the rows r > K/2, (a) gives at most Σ_{r=⌊K/2⌋+1}^{K} 1/(r+1) ≤ ln((K+1)/(⌊K/2⌋+1)) ≤ ln 2. The total is below 1 + 1.1347 + 0.6932 < 2.829. The second term of H is the same sum after the rotation. So α < 5.66 for every pair with D > 0.

### Step 5: conclusion

By (2.3), T1/T0 − 1 ≤ α/R < 5.66/R, for every chord, every b and every r. With Step 3, B(m,n) ≤ 1 + 5.66/R ≤ 1 + 11.32/max(ln(N+1), N/(p+1)). ∎

**Limits of the bound.** Theorem 1 gives a smaller bound than Theorem 4.1 of [1] only when 11.32/max(ln(N+1), N/(p+1)) is below the bound of [1]: on near squares for m + n above about e^54.7, on thin grids for (m+n)/(min(m,n)+1) above about 34. For small and medium grids the bounds (2.3) and the one of [1] are better. The constant 5.66 is valid but loose; in numerical checks on grids with m ≤ 24 and n ≤ 40 the largest α was below 1.

## Theorem 2: B(1,n) = 1 for all n

Let d_j = φ(0,j) − φ(1,j) > 0 (Step 1). The rung flows sum to 1, so Σ_j d_j = 1. The mean of φ over column j, a_j, satisfies a_j − a_{j+1} = 1/2 (a unit flow crosses each column cut on two arcs). A pair u, v with v right of or below u in both coordinates (weakly) has α < 0 by Step 1. The remaining pairs with level(v) > level(u) are u = (1,j), v = (0,l) with l ≥ j+2, and

φ(v) − φ(u) ≤ φ(0,j+2) − φ(1,j) = −1 + (d_j + d_{j+2})/2 ≤ −1/2 < 0.

So every pair has D ≤ 0 or α ≤ 0, and by Step 2 no chord helps. ∎

## Exact values for small grids

By Step 2 only chords with D > 0 and α > 0 can give a ratio above 1, and for a fixed chord the ratio is largest when the chord latency is 0: with z = βD − ℓ1 fixed, c1 and y are determined, and T1/T0 − 1 = (c1 − R)/(R + N(z + ℓ1)/D), which is largest for ℓ1 = 0 where it is positive. For a zero-latency chord and a fixed chord flow y the minimum-energy directed grid flow is x_e = max(0, potential drop); its potentials are piecewise linear in y, so (c1 − R)/(R + νz) is linear fractional between breakpoints and its maximum is at a breakpoint. The script `sim/exact.py` walks all pieces on [0,1] in rational arithmetic, checks the sign conditions and that the pieces adjoin, and returns the exact maximum for each grid.

| grid | B − 1 | decimal | optimal chord u → v |
|---|---|---|---|
| 1 × 1 to 1 × 6, k × k for k ≤ 6 | 0 | 0 | none |
| 2 × 3 | 5/3652 | 0.0013691 | (0,2) → (2,1) |
| 2 × 4 | 290/46559 | 0.0062287 | (0,2) → (2,1) |
| 2 × 5 | 83/12237 | 0.0067827 | (0,3) → (2,2) |
| 2 × 6 | 1918783/321978882 | 0.0059593 | (0,3) → (2,2) |
| 3 × 4 | 867/211235 | 0.0041044 | (0,3) → (3,1) |
| 3 × 5 | 9931728195/1583686542413 | 0.0062713 | (0,3) → (3,1) |
| **3 × 6** | **21579249/3035389607** | **0.0071092** | (0,4) → (3,2) |
| 7 × 7 | 1484733964/201739052095657 | 0.0000074 | (4,4) → (2,7) |

The file `sim/exact_table.txt` has all computed grids. For k × k with k ≤ 6 every pair with D > 0 has α < 0 (the largest α is −1/4, −1/7, −1/11, −47/990, −105/4988 for k = 2, ..., 6), so B(k,k) = 1; for k = 7 the pair u = (4,4), v = (2,7) has α = 239/720322 > 0, so B(7,7) > 1. Example for 2 × 5: a = r = 1, b = 15/26, zero-latency chord (0,3) → (2,2), T1/T0 = 12320/12237.

## Checks

The scripts need Python 3 with numpy and are run from the folder `sim/` (they import each other, so run them without the isolated mode).

- `python3 verify.py 2x3 3x6` rebuilds the optimum for the given grids, checks in exact arithmetic that both flows are equilibria (total cost equals the shortest path cost), recomputes both costs, and compares with a dense floating point sweep over all chords and all chord flows.
- `python3 exact.py` computes the exact maximum for the grids listed in its source.

## Not formalized

Theorem 1 is a written proof; there is no Lean proof. The values in the table are checked by the exact scripts above.

## Scope

Theorem 1 is a statement about the model of [1] and about the supremum over all chords, latencies and demands. It does not say that B(m,n) is close to the bound for any particular grid. For m + n up to the values in the table the true maximum is 1.0071092, far below the bound of [1]. It is open whether 3 × 6 gives the global maximum and whether B(k,k) > 1 for every k ≥ 7.

## References

1. Braess' Paradox in Uniform Affine Grid Networks. Preprint, arXiv:2608.28938, version 1, 28 August 2026.
