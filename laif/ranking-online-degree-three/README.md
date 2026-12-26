# Ranking on bipartite graphs with online degree at most 3: a competitive ratio of at least 0.6513

Posted 2026-12-26.

## Result

| Question | Result | Status |
|---|---|---|
| Competitive ratio of Ranking in online bipartite matching when every online vertex has at most 3 neighbours | at least 2251188449/3456000000 = 0.651385 (above 1 − 1/e = 0.632121) | Proof.paper, with an exact rational certificate (`sim/certificate.py`) |

Context. For online degree at most d the best guarantee of the randomized primal-dual framework with a nondecreasing
gain-sharing function is analysed in [1]: it is exact for d = 1 and d = 2 (0.7149 for the framework, 0.7177 for Ranking at d = 2)
and approaches 1 − 1/e as d grows, with rates but without a numerical value at d = 3. The bound here is a concrete value at d = 3 in the same framework.
For the integral optimum I(3) the known upper bound is 0.684132 [2]; the exact value is not determined.

Scope. Same framework as [1]; the gain function below is a 40-step function and a finer function gains at most about 2 · 10⁻⁴.
Nothing is claimed for the upper bound.

## Ranking and the dual argument

Each offline vertex gets an independent uniform rank in [0, 1]. Online vertices arrive one by one with at most 3 neighbours each; an
arriving vertex is matched to its free neighbour of smallest rank, if there is one. Fix a nondecreasing g : [0, 1] → [0, 1] with
g(1) = 1, G(t) = ∫₀ᵗ g and H = G(1). When an offline vertex of rank r is matched to an online vertex, give the offline vertex the share
α = g(r) and the online vertex β = 1 − g(r); all other shares are 0. The shares sum to the size of the matching. So if
E[α_u + β_v] ≥ c for every edge (u, v) of a maximum matching, the expected matching has size at least c times the maximum.

## Step 1: the gain of one edge

Fix an edge (u, v) of a maximum matching, u offline and v online. Fix the ranks of all offline vertices except u and run Ranking
without u. Let t be the largest match rank (1 if unmatched) among the online neighbours of u that arrive before v (t = 0 if
there are none) and y the match rank of v (1 if unmatched, with 1 − g(1) = 0). Adding an offline vertex never raises the match
rank of any online vertex. Now insert u with rank r:

- r < t: u is matched before v, so α_u = g(r), and β_v ≥ 1 − g(y);
- t < r < y: u is free when v arrives and has the best rank, so v takes u and α_u + β_v = 1;
- r > max(t, y): v is matched as without u, so α_u + β_v ≥ 1 − g(y).

Integrating over r gives E[α_u + β_v | other ranks] ≥ h(t, y) with
h(t, y) = G(t) + (y − t)⁺ + (1 − g(y))(1 − (y − t)⁺), and h(t, 1) = G(t) + 1 − t ≥ H because g ≤ 1.

## Step 2: a second free neighbour of v

Let w₁, w₂ be the other neighbours of v (a vertex of lower degree has fewer). Run Ranking without u, w₁, w₂; this gives thresholds a₁, a₂
(the rank below which w₁, w₂ are matched before v arrives) and T (the value of t). If w₁ is added with rank r₁ < a₁, it is matched
earlier by another online vertex; then the thresholds of w₂ and u become s₂(r₁) ≤ a₂ and t₂(r₁) (adding an offline vertex never raises
a match rank), and symmetrically s₁(r₂) ≤ a₁, t₁(r₂). The ranks r₁, r₂ are independent of the run without u, w₁, w₂, so conditioning on
them is legitimate. The cases for the pair (t, y) are disjoint and exhaustive:

- r₁ > a₁ and r₂ > a₂: both are free when v arrives, (t, y) = (T, min(r₁, r₂));
- r₁ < a₁ and r₂ > s₂(r₁): only w₂ is free, (t, y) = (t₂(r₁), r₂);
- r₂ < a₂ and r₁ > s₁(r₂): only w₁ is free, (t, y) = (t₁(r₂), r₁);
- otherwise neither is free, y = 1 and the value is at least H by Step 1.

## Step 3: the inequality

Let e(a) = min(0, min over t and s ≤ a of ∫ₛ¹ (h(t, r) − H) dr). Integrating the cases and using s₂ ≤ a₂, s₁ ≤ a₁ gives

E[α_u + β_v] ≥ H + ∬ over {r₁ > a₁, r₂ > a₂} of (h(T, min(r₁, r₂)) − H) dr₁ dr₂ + a₁·e(a₂) + a₂·e(a₁).

For degree 2 the bound is at least H + e(1) and for degree 1 at least H. The minimum over (a₁, a₂, T) in [0, 1]³ gives the ratio.

## The certificate

`sim/certificate.py` fixes a 40-step function g (in thousandths: 457 on the first eleven steps, then 515, 526, 539, 552, 564, 577,
589, 602, 615, 631, 646, 657, 688, 705, 720, 734, 751, 770, 787, 805, 822, 839, 859, 879, 899, 920, 941, 996, 1000), so H = 5231/8000.
It evaluates the minimum in exact rational arithmetic on a grid of 120 cells. Between grid points the expression is concave
separately in a₁, in a₂ and in the cell variable of e, so the value at the upper node is a valid lower bound; in t it is linear up to a convex kink,
which costs at most g·w²/4 (one line) and g·w²/2 (two lines) for cell width w, and the script subtracts these penalties. The minimum is at
the grid point (t, a₁, a₂) = (84, 83, 83)/120 and equals 2251188449/3456000000 = 0.6513855...; the run takes a few seconds. An independent
floating-point minimization on a dense grid gives 0.65145. For degree 2 the bound is H + e(1) = 0.65266 and for degree 1 it is H = 0.653875, both above the certified value.

## Checks

- `sim/check_structure.py`: an independent simulation of Ranking on 150000 random instances with online degree 3 tests the case structure of
  Step 2 and the gain bound of Step 1 pointwise; there are no violations.
- On the hard instances of [2] (layered gadgets with 81 and 243 vertices) Ranking attains 0.684, above the certified bound.

## References

[1] Certifying capacity and gaps of the rank-dependent gain-sharing framework for Ranking, arXiv:2610.17545.
[2] The fractional-integral gap in online bipartite matching with bounded online degree, preprint, 2026 (Zenodo 25184015).
