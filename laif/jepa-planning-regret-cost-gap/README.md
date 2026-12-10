# Planning regret of a latent world model: the cost-gap gradient at the optimal plan

2026-12-09

A planner that ranks action sequences with a learned world model optimizes the model's cost Ĵ in place of the true
cost J. Which prediction error of the model governs its regret? In [1] the regret is bounded by twice the largest gap
|Ĵ − J| over all candidate plans, and one-step validation error is reported to be uncorrelated with control success (also in [6]); in [3]
the 9-step imagination error tracks planning success; in [4] the planning regret is bounded by the JEPA pretraining
risk. This folder complements the bound of [1] in the smooth regime:
when both costs are strongly convex and smooth in the plan, the regret is quadratic in the model error, and it depends
only on the gradient of the cost gap Ĵ − J at the true optimal plan, with matching upper and lower bounds. For a linear
latent model with quadratic cost, this gradient is the model's rollout error along the planner's own optimal actions
(plus a term that vanishes when the goal can be tracked exactly). In linear worlds this on-plan error predicts regret
to within a factor of 1.1 to 4 at fixed one-step error, while the one-step error misses it by factors of 9 to 1000
and the rollout error under random actions by factors of 2 to 66. In a nonlinear latent world, the rollout error
along the executed plan ranks 60 trained models by their held-out regret with Spearman correlation 0.95, against 0.71
for the one-step validation error.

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
order, and only the gradient of the gap at one plan enters. A bound of the first-order form, with a maximum of the
rollout error over all candidates, also appears in [5]. For linear quadratic control, a regret quadratic in the
parameter error is known for the certainty-equivalent controller [2]. The two bounds of Theorem 1 are attained by
J(v) = v²/2, Ĵ(v) = (v − c)²/2.

**Corollary 2 (linear latent model, quadratic cost).** Let the latent state follow z_{t+1} = A z_t + B u_t, so that the
stacked trajectory over P steps is Φ z₀ + G u, and let the model (Â, B) give Φ̂, Ĝ. For the plan cost
J(u) = ‖Φ z₀ + G u − S g‖² + λ ‖u‖² with goal g (S stacks P copies of the identity) and the model cost Ĵ in the same form,

    d = 2 (Ĝᵀ e + (Ĝ − G)ᵀ r⋆),

where e = (Φ̂ − Φ) z₀ + (Ĝ − G) u⋆ is the model's rollout error along the optimal actions u⋆ and r⋆ = Φ z₀ + G u⋆ − S g
is the optimal tracking residual. The costs are exactly quadratic, J(v) = J(u) + ⟨∇J(u), v − u⟩ + ‖G(v − u)‖² + λ‖v − u‖²,
so Theorem 1 applies with μ = μ̂ = 2λ, L = 2(λ + ‖G‖²) and L̂ = 2(λ + ‖Ĝ‖²) (operator norms): with u⋆ and û the
stationary plans of J and Ĵ,

    λ / (4 (λ + ‖Ĝ‖²)²) ‖d‖²  ≤  J(û) − J(u⋆)  ≤  (λ + ‖G‖²) / (4 λ²) ‖d‖².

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

**Model selection in a nonlinear latent world.** State z ∈ ℝ⁴, action u ∈ ℝ², true dynamics
z' = A z + B u + 0.15 sin(Q z) with a non-normal A, horizon P = 10, λ = 0.1. The models are z' = Θ (z, u, tanh(R z + b))
with fixed random features (50 to 400 of them), fitted by ridge regression (ridge 10⁻⁴ to 10⁻²) on 1500 transitions
from five data regimes (broad one-step samples, random-action rollouts, rollouts of the model's own plans with
aggregation, the same mixed half and half with random rollouts, and the true optimal plans): 60 models per world. The
planner minimizes the model cost with L-BFGS from zero actions. For each model, the held-out regret is the mean over 200
held-out start states and goals of the true cost of its plan minus the best true cost found. Spearman correlation
between regret and each error measure across the 60 models, mean ± standard error over 5 worlds, and the regret of the
model each measure selects, relative to the best of the 60:

| Error measure | Spearman, mean regret | Spearman, median regret | Selected model, regret / best |
|---|---|---|---|
| One-step validation error | 0.71 ± 0.10 | 0.81 | 1.54 |
| Rollout error over P steps, random actions | 0.56 ± 0.12 | 0.33 | 1.54 |
| Rollout error along the true optimal plans | 0.64 ± 0.16 | 0.84 | 1.23 |
| Rollout error along the executed model plan | 0.95 ± 0.01 | 0.74 | 1.12 |

The rollout error along the executed plan needs only the predicted and the observed trajectory of the plan that was
run. The regret has heavy tails, since a small model error can move the planner to another local optimum; the mean
regret follows these tails, and for the median regret the one-step error and the error along the true optimal plans
rank the models about as well.

## Scope

| Statement | Status |
|---|---|
| Theorem 1 | Lean (`regret_bounds`) |
| Corollary 2: expansion, gradient formula and regret bound with constants | Lean (`qcost_expand`, `gap_grad`, `linear_regret_bounds`) |
| Numerical comparison | numerical, `sim/`; linear worlds with small model errors |
| Model selection | numerical, `sim/select_models.py`; one family of 4-dimensional nonlinear worlds, 5 worlds, 60 models each |

The hypotheses are the first-order forms of strong convexity and smoothness; Theorem 1 is local to the extent that they
hold only near u⋆ and û. The planner is open loop with quadratic cost and a gradient-based optimizer; sampling-based
planners are not covered by the numerics.

## Lean

`lean/PlanRegret/Bound.lean` (library `PlanRegret`, Lean 4 with the Mathlib revision in `lean/lake-manifest.json`):

- `regret_bounds`: Theorem 1 for a real inner product space, with the gradients given as maps and the convexity and
  smoothness assumptions in the first-order form above.
- Non-vacuity: `regret_bounds_content` shows that on ℝ with J(v) = v²/2 and Ĵ(v) = (v − c)²/2, c ≠ 0, all hypotheses
  hold with constants 1, the regret c²/2 is positive, and it equals the upper bound.

- `lean/PlanRegret/Linear.lean`: the quadratic cost `qcost` and its gradient `qgrad` for continuous linear maps between
  real Hilbert spaces; `qcost_expand` (exact second-order expansion, so `qgrad` is the gradient), `qcost_lower`,
  `qcost_upper`, `qgrad_mono`, `qgrad_lip` (the hypotheses of Theorem 1 with the constants of Corollary 2), `gap_grad`
  (the gradient formula) and `linear_regret_bounds` (Corollary 2).
- Non-vacuity: `linear_regret_content` shows that on ℝ with G = 1, Ĝ = 2, c = ĉ = −1 and λ = 1 the stationary plans are
  1/2 and 2/5, the regret is 1/50 > 0, and the gradient d is nonzero.

`lean/axioms.txt` lists the axioms of every theorem: only `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: the simulations.

## Simulations

- `sim/proxy.py`: the diagonal world z' = ρ z + u + w with 32 modes and the exact mean regret of the open-loop planner.
- `sim/weights.py`: per-mode weights of regret, one-step error and random-action rollout error for small model errors,
  for P = 4, 12, 30 (asserts that the random-action rollout error has the smaller spread).
- `sim/onplan.py`: regret against the on-plan error in the diagonal world for λ = 0.3, 0.03, 0.003.
- `sim/onplan_nonnormal.py`: 200 random coupled systems; asserts the bounds of Theorem 1 with the constants of
  Corollary 2.
- `sim/proxies_nonnormal.py`: three coupled systems, 300 model errors each at equal one-step error; asserts that the
  on-plan error has the smallest spread.

- `sim/nlworld.py`: the nonlinear world, the random-feature models, the planner with adjoint gradients (checked
  against finite differences when run directly) and the evaluation on held-out tasks; `sim/onplan_train.py`: the five
  data regimes.
- `sim/select_models.py`: `python select_models.py s` trains and evaluates the 60 models of world s (about 25 minutes
  on one core) and writes `select_s.json`; `sim/select_summary.py` gives the table above from `select_0.json` to
  `select_4.json` (included) and asserts that the error along the executed plan has the highest correlation and selects
  a better model than the one-step and random-action errors.

The scripts for the linear worlds run in a few seconds on one core.

## References

1. H. You, Y. Zhang, M. Ran, Z. Yang, Z. Zhang, W. Xue, J. Song, X. Tian, Y. Guo. A control theory of predictability
   in latent world models. arXiv:2607.10362, 2026.
2. H. Mania, S. Tu, B. Recht. Certainty equivalence is efficient for linear quadratic control. NeurIPS 2019,
   arXiv:1902.07826.
3. A. Zholus et al. RoboJEPA: Scaling robotic latent world models. arXiv:2610.10515, 2026.
4. J. Cui et al. A generalization theory for JEPA-based world models. arXiv:2606.27014, 2026.
5. Y. Wu et al. Two actions from one state: fork futures teach JEPA world models to compare. arXiv:2611.28350, 2026.
6. J. Cheung, Z. He. One-step prediction fidelity is a poor proxy for planning performance in JEPA world models.
   arXiv:2610.19375, 2026.
