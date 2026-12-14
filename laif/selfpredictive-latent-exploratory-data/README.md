# Self-predictive latent models from exploratory data, without optimism

2026-12-13

In rich-observation reinforcement learning with latent dynamics [1], an observation x is emitted from a latent state
s by a decodable emission, a decoder φ maps observations to latent states, and a latent model M predicts the next
reward and latent state. The self-predictive error of a pair (M, φ) at (x, a) is

  Δ_h(M, φ)(x, a) = D_H²( M_h(φ(x), a), φ_{h+1}♯M*_obs,h(x, a) ),

the squared Hellinger distance between the predicted joint law of (r, s′) and the law of (r, φ(x′)) under the true
dynamics. In [1] self-predictive estimation is combined with a latent planner through an optimism term, which makes
the estimation error controllable along the policies the planner plays, and the authors expect that with additional
exploratory data, as in hybrid reinforcement learning, the optimism term can be removed ([1], footnote 10). This
folder gives an offline analogue of that statement, with an explicit rate: exploratory data alone, a plug-in planner,
and no optimism.

## Results

- **Occupancy-flow lemma.** For any decoder φ, latent model M and observation policy π, with q_h the law of
  (φ(x_h), a_h) under π and π̄_h(a | s) = q_h(s, a)/q_h(s) (arbitrary where q_h(s) = 0), the value of π in the true system and the value of the
  Markov latent policy π̄ in M differ by at most Σ_h (e_h + δ_h) ≤ H (e_init + Σ_h e_h), where
  e_h = E_{d^π_h} TV(M_h(φ(x), a), φ♯M*_obs,h(x, a)) and e_init is the error of the initial latent law.
- **No optimism from exploratory data.** Let the data be n trajectories of a behaviour policy with occupancies μ_h,
  let Π_lat be a set of latent policies that contains π*_lat and the optimal policy π_M of every M ∈ M_lat, and let
  C = max_{π ∈ Π_lat∘Φ} max_h ‖d^π_h/μ_h‖_∞ be the concentrability over these policies acting on a decoded state.
  Let (M̂, φ̂) be the debiased maximum likelihood estimate of [1, Algorithm 4] without its optimism term, and π̂ the
  optimal policy of M̂ composed with φ̂. Under decoder and latent model realizability and mismatch completeness [1,
  Assumption 4.4], with probability 1 − δ,

  J(π*) − J(π̂) ≤ 2H √((H + 1) C β/n),  β = H β′,  β′ = O(log(|M_lat| |L_lat| |Φ| H/δ)),

  so n = O(H⁴ C β′/ε²) trajectories give risk ε. Coverage is needed only for π* and for
  the policies π_M∘φ (M ∈ M_lat, φ ∈ Φ) that the procedure can return, and the rate is ε⁻².

## Setting

Episodes of horizon H, finite action set A, rewards in [0, 1], and a latent MDP M*_lat whose states are emitted as
observations by a decodable emission ψ*, as in [1]. The decoder class Φ contains the true decoder φ*, the latent
model class M_lat contains M*_lat, and the class L_lat contains every Γ_φ∘M for φ ∈ Φ and M ∈ M_lat, where
Γ_φ(s′ | s) = P_{x∼ψ*(s)}(φ(x) = s′) is the mismatch function of [1]. The data are n independent trajectories of a
fixed behaviour policy; μ_h is its occupancy over (x_h, a_h). Steps run over h = 0, …, H, where step 0 predicts the
initial latent state φ_1(x_1) from an empty context, and completeness includes Γ_φ∘M_0. D_H² = ∫(√p − √q)², so
TV ≤ D_H.

C depends on the behaviour only through the latent MDP when the behaviour acts on the true latent state, b = b_lat∘φ*.
By [1, Lemma C.2], the occupancy of π_lat∘φ at x is ψ*(x | φ*(x)) times the latent occupancy of the stochastic policy
Γ_φ∘π_lat at φ*(x); with Γ_φ* = id the same holds for the behaviour. The emission factor cancels in the ratio, so

  C ≤ max_{π ∈ Γ_Φ∘Π_lat} max_h ‖d^π_{lat,h}/d^{b}_{lat,h}‖_∞ / min_{s,a} b_lat(a | s),

which does not depend on the observation space. For example, if the latent transitions do not depend on the action
and the behaviour plays uniform actions, then C ≤ |A| for every decoder class. A behaviour that treats observations
of one latent state differently can make C much larger than this latent quantity.

## Proofs

**Occupancy-flow lemma.** Write d_h = d^π_h and let q̂_h be the occupancy of π̄ in M. The law of φ(x_{h+1}) under π
is q_{h+1}(s′) = Σ_{x,a} d_h(x, a) [φ♯M*_obs,h(x, a)](s′), and q_{h+1}(s′, a′) = q_{h+1}(s′) π̄_{h+1}(a′ | s′). In M,
q̂_{h+1}(s′) = Σ_{s,a} q̂_h(s, a) M_h(s, a)(s′), with the same π̄ on actions. Grouping x by φ(x) = s gives
Σ_{x,a} d_h(x, a) M_h(φ(x), a) = Σ_{s,a} q_h(s, a) M_h(s, a), so by convexity of total variation

  δ_{h+1} := TV(q_{h+1}, q̂_{h+1}) ≤ δ_h + e_h,  δ_1 ≤ e_init.

The expected reward at step h under π is Σ_{x,a} d_h(x, a) r̄_h(x, a), where r̄_h(x, a) is the mean reward under
φ♯M*_obs,h(x, a). Replacing r̄_h(x, a) by the mean reward r̂_h(φ(x), a) of M changes it by at most e_h, since the
reward is a coordinate of the joint law. Then Σ_{s,a} q_h r̂_h and Σ_{s,a} q̂_h r̂_h differ by at most δ_h, since both
are probability vectors and r̂_h ∈ [0, 1]. Summing over h gives |J(π) − J_M(π̄)| ≤ Σ_h (e_h + δ_h), and the recursion
gives δ_h ≤ e_init + Σ_{k<h} e_k, hence the bound H (e_init + Σ_h e_h).

**Theorem.** Write ε_h(π) = E_{d^π_h} TV(M̂_h(φ̂(x), a), φ̂♯M*_obs,h(x, a)), and include the initial law as step 0.
For π̂ = π_M̂∘φ̂ the policy depends on x only through φ̂(x), so π̄ = π_M̂ and the lemma gives
J_M̂(π_M̂) − J(π̂) ≤ H Σ_h ε_h(π̂). For π* = π*_lat∘φ*, the lemma gives a Markov latent policy π̄ with
J(π*) − J_M̂(π̄) ≤ H Σ_h ε_h(π*) (π̄ extended by π_M̂ where its fibre has no mass), and J_M̂(π̄) ≤ J_M̂(π_M̂) since π_M̂ is optimal in M̂. Adding the two inequalities,

  J(π*) − J(π̂) ≤ H Σ_h (ε_h(π*) + ε_h(π̂)).

Both policies lie in Π_lat∘Φ, so for each of them TV ≤ D_H, Jensen and concentrability give
ε_h(π) ≤ √(E_{d^π_h} Δ_h) ≤ √(C E_{μ_h} Δ_h(M̂, φ̂)), and Cauchy-Schwarz over h gives
Σ_{h=0}^H √(C E_μ Δ_h) ≤ √((H + 1) C Σ_h E_μ Δ_h) (C ≥ 1, and step 0 has ratio 1). The estimation step follows
[1, Lemma G.1] with the optimism term removed: the loss there is the debiased log likelihood plus an additive term
proportional to γ⁻¹, and the argument (a tangent sequence bound for the log likelihood [2, Lemma 24] and mismatch
completeness) does not use that term. Applied to the observed contexts it bounds the in-sample sum
Σ_i Σ_h E_{a∼π_b} Δ_h(M̂, φ̂)(x_h^(i), a) by O(β′); here each context is the observed one,
and only the target (r_h, x_{h+1}) is resampled. Since the trajectories are independent and the per-trajectory sum
Σ_h Δ_h lies in [0, 2(H + 1)], a Bernstein bound with a union bound over M_lat∘Φ passes from the in-sample sum to
Σ_h E_{μ_h} Δ_h(M̂, φ̂) ≤ β/n with β = H β′ (the factor H comes from the range of the per-trajectory sum). Combining the three displays gives the theorem.

**Remark (a possible gap in a tangent step of [1]).** In the proof of [1, Lemma G.1], eq. (64) evaluates the tangent
sequence on fresh trajectories and factorizes the expectation over the steps of a trajectory, using

  −log E_traj Π_h Z_h ≥ ½ Σ_h E_{d_h} D_H²(M_h(φ(x), a), φ♯M*_obs,h(x, a)),  Z_h = √(M_h/φ♯M*_obs,h) at the sample.

Each step alone satisfies this ([1, Lemma G.3]), but within a trajectory x_{h+1} is the next context, so the factors
are dependent and the product inequality can fail: in `sim/tangent_check.py` a model that underpredicts a branch
of mass p = 0.2 at step 1 and is wrong on that branch at step 2 gives 0.112 on the left against 0.306 on the right.
This hints at a possible gap in that step. The route above, with observed contexts and a concentration step across
trajectories, gives the conclusion of [1, Lemma G.1] up to a factor of order H in the logarithmic term, which is
the form used here.

## Scope

- The statistical assumptions are those of [1]: realizable decoder and latent model, and mismatch completeness,
  which is what makes the self-predictive error estimable across decoders. The data are exploratory in the sense of
  concentrability over Π_lat∘Φ; the planner is exact in M̂ (a planner with error ε_plan adds ε_plan).
- Reward-free self-prediction admits the collapsed decoder as an exact zero-error solution. In the bound the reward
  is part of the predicted law, so a decoder that merges states of different reward has positive Δ on covered data.
- The constants are not optimized; the result is a sample bound, not a computational one.

## Simulations

- `flow_lemma.py`: the occupancy-flow lemma computed exactly on 300 random decodable latent MDPs (2 to 5 latent
  states, 1 to 3 observations per state, 2 or 3 actions, horizon 1 to 6), with random decoders (a random fraction of
  observations mapped to a random latent state), random latent models and random stochastic observation policies.
  It asserts the recursion δ_{h+1} ≤ δ_h + e_h and the value bound; the largest ratio of the value gap to the bound
  is 0.865. With φ = φ* and the true latent model the errors vanish and the values agree exactly.
- `tangent_check.py`: both sides of the trajectory-level inequality of the Remark, computed exactly. It asserts the
  single-step inequality on 200 random instances with H = 1 and finds the ratio 0.365 on the targeted instance;
  random instances with H = 2, 3 stay above 1.

## Lean

`lean/OffSelfPred/Flow.lean` (Lean 4, Mathlib rev d875a8de) checks the algebra of the proof:

- `delta_le`, `flow_total`: the recursion δ_{h+1} ≤ δ_h + e_h with δ_0 ≤ e_init gives Σ_{h<H} (e_h + δ_h) ≤
  H (e_init + Σ_{h<H} e_h) for nonnegative errors.
- `mean_le_sqrt_conc`: for a probability vector d ≤ C μ and f ≥ 0, Σ d f ≤ √(C Σ μ f²) (Jensen and concentrability).
- `sum_sqrt_le`: Σ_{h<H} √a_h ≤ √(H Σ a_h).
- `risk_bound`: the assembly: a risk at most K Σ_{h<N} (e_h + e′_h) with e_h, e′_h ≤ √(C Δ_h) is at most
  2K √(N C Σ_h Δ_h); the theorem uses K = H and N = H + 1.
- `flow_total_nonvacuous`, `mean_nonvacuous`, `risk_bound_nonvacuous`: explicit instances that satisfy every
  hypothesis of the corresponding theorem with positive errors; `mean_nonvacuous` has a strict inequality (1 against
  √2) and `risk_bound_nonvacuous` attains the bound with risk 1.

`lean/OffSelfPred/Occupancy.lean` checks the occupancy-flow lemma for finite observation, latent and action sets,
with the occupancies defined by their recursions from the initial laws, transitions and policies:

- `gap_zero`, `gap_succ`: δ_0 = e_init and δ_{h+1} ≤ δ_h + e_h, with e_h = E_{d^π_h} TV(M_h(φ(x), a), φ♯P_h(x, a))
  (`step_bound` is the fibre grouping and convexity step).
- `value_step`: at step h the expected rewards in the true system and in M differ by at most e^r_h + δ_h, with
  e^r_h = E_{d^π_h} |r̄_h(x, a) − r̂_h(φ(x), a)| (`mean_diff_le_tv`: means of a [0, 1] function under two laws differ by
  at most their total variation).
- `occupancy_flow`: |J(π) − J_M(π̄)| ≤ Σ_{h<H} (e^r_h + δ_h) ≤ H (e_init + Σ_{h<H} (e_h + e^r_h)). The state and reward
  errors appear separately; both are at most the total variation of the joint law used in the statement above.
- `pibar_spec`: π̄_h(a | s) = q_h(s, a)/q_h(s), uniform where q_h(s) = 0, is a policy and satisfies the conditional
  law hypothesis of the lemma.
- `occupancy_flow_tight`: one observation, state and action with true reward 1 and model reward 0 give value gap 1,
  equal to the bound.

`lean/axioms.txt` lists the axioms of every theorem: only `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: the occupancy-flow lemma for infinite observation spaces (Lean covers finite sets), the estimation step after [1, Lemma G.1], and the occupancy identity of [1, Lemma C.2].

## References

1. P. Amortila, D. J. Foster, N. Jiang, A. Krishnamurthy, Z. Mhammedi. Reinforcement learning under latent dynamics:
   toward statistical and algorithmic modularity. NeurIPS 2024, arXiv:2410.17904.
2. A. Agarwal, S. Kakade, A. Krishnamurthy, W. Sun. FLAMBE: structural complexity and representation learning of
   low rank MDPs. NeurIPS 2020.
