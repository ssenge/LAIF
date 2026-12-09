# Planning regret of a latent world model: the cost-gap gradient at the optimal plan

2026-12-09

A planner that ranks action sequences with a learned world model optimizes the model's cost Ĵ in place of the true
cost J. Which prediction error of the model governs its regret? In [1] the regret is bounded by twice the largest gap
|Ĵ − J| over all candidate plans, and one-step validation error is reported to be uncorrelated with control success; in [3]
the 9-step imagination error tracks planning success. This folder complements the bound of [1] in the smooth regime:
when both costs are strongly convex and smooth in the plan, the regret is quadratic in the model error, and it depends
only on the gradient of the cost gap Ĵ − J at the true optimal plan, with matching upper and lower bounds. For a linear
latent model with quadratic cost, this gradient is the model's rollout error along the planner's own optimal actions
(plus a term that vanishes when the goal can be tracked exactly). In linear worlds this on-plan error predicts regret
to within a factor of 1.1 to 4 at fixed one-step error, while the one-step error misses it by factors of 9 to 1000
and the rollout error under random actions by factors of 2 to 66.

## Results

**Theorem 1 (two-sided regret bound).** Let J and Ĵ be costs on a real inner product space with gradients ∇J and ∇Ĵ.
Let u⋆ minimize J and û minimize Ĵ. Assume J is μ-strongly convex and L-smooth around u⋆, that is

    μ/2 ‖v − u⋆‖² ≤ J(v) − J(u⋆) − ⟨∇J(u⋆), v − u⋆⟩ ≤ L/2 ‖v − u⋆‖²   for all v,

and that ∇Ĵ is μ̂-strongly monotone and L̂-Lipschitz. With d = ∇Ĵ(u⋆) − ∇J(u⋆), the gradient of the cost gap at the
true optimum,

    μ / (2 L̂²) ‖d‖²  ≤  J(û) − J(u⋆)  ≤  L / (2 μ̂²) ‖d‖².

Proof. Since ∇J(u⋆) = 0 and ∇Ĵ(û) = 0, d = ∇Ĵ(u⋆) − ∇Ĵ(û). Strong monotonicity and the Cauchy-Schwarz inequality give
μ̂ ‖û − u⋆‖² ≤ ‖d‖ ‖û − u⋆‖, so ‖û − u⋆‖ ≤ ‖d‖/μ̂, and the Lipschitz bound gives ‖d‖ ≤ L̂ ‖û − u⋆‖. The quadratic bounds
on J at v = û finish the proof.

The bound of [1] is first order in the cost gap and takes a supremum over all candidates; here the regret is second
order, and only the gradient of the gap at one plan enters. For linear quadratic control, a regret quadratic in
the parameter error is known for the certainty-equivalent controller [2]. Both bounds are attained by J(v) = v²/2, Ĵ(v) = (v − c)²/2.

**Corollary 2 (linear latent model, quadratic cost).** Let the latent state follow z_{t+1} = A z_t + B u_t, so that the
stacked trajectory over P steps is Φ z₀ + G u, and let the model (Â, B) give Φ̂, Ĝ. For the plan cost
J(u) = ‖Φ z₀ + G u − S g‖² + λ ‖u‖² with goal g (S stacks P copies of the identity) and the model cost Ĵ in the same form,

    d = 2 (Ĝᵀ e + (Ĝ − G)ᵀ r⋆),

where e = (Φ̂ − Φ) z₀ + (Ĝ − G) u⋆ is the model's rollout error along the optimal actions u⋆ and r⋆ = Φ z₀ + G u⋆ − S g
is the optimal tracking residual. Theorem 1 applies with μ = 2(λ + σ_min(G)²), L = 2(λ + σ_max(G)²), and μ̂, L̂ from Ĝ.
When r⋆ = 0, the regret is therefore of order ‖e‖²: the error that counts is the on-plan rollout error, not the
one-step error and not the rollout error under other actions.

**Numerical comparison.** Open-loop planner over horizon P with λ = 0.3, regret averaged exactly over z₀ and g
(Gaussian). The table gives the spread (largest over smallest) of regret divided by each error measure.

| Setting | One-step error | Rollout error over P steps, random actions | On-plan rollout error |
|---|---|---|---|
| Diagonal world, small model error, persistence ρ from 0 to 0.995, P = 4 | 9 | 2.0 | 1.5 |
| same, P = 12 | 135 | 3.9 | 2.1 |
| same, P = 30 | 1006 | 7.8 | 2.4 |
| Coupled non-normal world (6 states, 2 inputs, P = 12), 300 random model errors of equal one-step size, three systems | 85 to 147 | 9 to 66 | 1.1 to 3.8 |

In the diagonal world the ratio of regret to on-plan error lies between 0.41 and 1 and tends to 1 as λ → 0 (spread
1.01 at λ = 0.003), while against the one-step error it grows about as P². In the coupled world the ratio lies between
0.36 and 1.57 over 200 random systems; values above 1 come from the residual term in Corollary 2.

## Scope

| Statement | Status |
|---|---|
| Theorem 1 | Lean (`regret_bounds`) |
| Corollary 2: gradient formula and constants | Claim (direct computation), checked numerically in `sim/onplan_nonnormal.py` |
| Numerical comparison | numerical, `sim/`; linear worlds with small model errors |

The hypotheses are the first-order forms of strong convexity and smoothness; Theorem 1 is local to the extent that they
hold only near u⋆ and û. The planner is open loop with quadratic cost; nonlinear latent models and sampling-based
planners are not covered by the numerics.

## Lean

`lean/PlanRegret/Bound.lean` (library `PlanRegret`, Lean 4 with the Mathlib revision in `lean/lake-manifest.json`):

- `regret_bounds`: Theorem 1 for a real inner product space, with the gradients given as maps and the convexity and
  smoothness assumptions in the first-order form above.
- Non-vacuity: `regret_bounds_content` shows that on ℝ with J(v) = v²/2 and Ĵ(v) = (v − c)²/2, c ≠ 0, all hypotheses
  hold with constants 1, the regret c²/2 is positive, and it equals the upper bound.

`lean/axioms.txt` lists the axioms of both theorems: only `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: Corollary 2 and the simulations.

## Simulations

- `sim/proxy.py`: the diagonal world z' = ρ z + u + w with 32 modes and the exact mean regret of the open-loop planner.
- `sim/weights.py`: per-mode weights of regret, one-step error and random-action rollout error for small model errors,
  for P = 4, 12, 30 (asserts that the random-action rollout error has the smaller spread).
- `sim/onplan.py`: regret against the on-plan error in the diagonal world for λ = 0.3, 0.03, 0.003.
- `sim/onplan_nonnormal.py`: 200 random coupled systems; asserts the bounds of Theorem 1 with the constants of
  Corollary 2.
- `sim/proxies_nonnormal.py`: three coupled systems, 300 model errors each at equal one-step error; asserts that the
  on-plan error has the smallest spread.

Each script runs in a few seconds on one core.

## References

1. H. You, Y. Zhang, M. Ran, Z. Yang, Z. Zhang, W. Xue, J. Song, X. Tian, Y. Guo. A control theory of predictability
   in latent world models. arXiv:2607.10362, 2026.
2. H. Mania, S. Tu, B. Recht. Certainty equivalence is efficient for linear quadratic control. NeurIPS 2019,
   arXiv:1902.07826.
3. A. Zholus et al. RoboJEPA: Scaling robotic latent world models. arXiv:2610.10515, 2026.
