import Mathlib

/-!
# Adaptive learners with bounded outcome probabilities

A learner with `N` rounds picks a setting, observes an outcome in a finite set `O` drawn from
a kernel `K g σ`, and continues; after `N` rounds it outputs a hypothesis. `Strat N` is the type
of such deterministic strategies, and `succ K g L` the probability that `L` outputs `g` when the
truth is `g`.

* `succ_le_one`: success probabilities are at most one for a sub-normalized kernel.
* `sum_good_succ_le`: if `K g σ o ≤ c` for every `g` in a set `good`, then
  `∑_{g ∈ good} succ K g L ≤ (c · #O)^N`.
* `learner_bound`: if every `g` in a finite class `R` is identified with probability at least
  `a` by a mixture of strategies, then `a · #R ≤ (c · #O)^N + #(R \ good)`.
* `learner_bound_content`: the bound is attained (a learner that guesses one fixed hypothesis).
-/

namespace GsAdaptive

open Finset

universe u

variable {Γ Act O : Type u} [Fintype O] [DecidableEq Γ]

/-- Deterministic adaptive strategies with `N` rounds. -/
def Strat (Γ Act O : Type u) : ℕ → Type u
  | 0 => Γ
  | N + 1 => Act × (O → Strat Γ Act O N)

/-- The output of a strategy with no rounds left. -/
def Strat.out {Γ Act O : Type u} (L : Strat Γ Act O 0) : Γ := L

/-- Probability that the strategy outputs the truth `g`. -/
noncomputable def succ (K : Γ → Act → O → ℝ) (g : Γ) : {N : ℕ} → Strat Γ Act O N → ℝ
  | 0, L => if g = L.out then 1 else 0
  | _ + 1, L => ∑ o, K g L.1 o * succ K g (L.2 o)

theorem succ_nonneg (K : Γ → Act → O → ℝ) (hK0 : ∀ g σ o, 0 ≤ K g σ o) (g : Γ) :
    ∀ {N : ℕ} (L : Strat Γ Act O N), 0 ≤ succ K g L
  | 0, L => by simp only [succ]; split_ifs <;> norm_num
  | N + 1, L => by
      simp only [succ]
      exact sum_nonneg fun o _ => mul_nonneg (hK0 _ _ _) (succ_nonneg K hK0 g (L.2 o))

theorem succ_le_one (K : Γ → Act → O → ℝ) (hK0 : ∀ g σ o, 0 ≤ K g σ o)
    (hK1 : ∀ g σ, ∑ o, K g σ o ≤ 1) (g : Γ) :
    ∀ {N : ℕ} (L : Strat Γ Act O N), succ K g L ≤ 1
  | 0, L => by simp only [succ]; split_ifs <;> norm_num
  | N + 1, L => by
      simp only [succ]
      calc ∑ o, K g L.1 o * succ K g (L.2 o) ≤ ∑ o, K g L.1 o * 1 :=
            sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
              (succ_le_one K hK0 hK1 g (L.2 o)) (hK0 _ _ _)
        _ ≤ 1 := by simpa using hK1 g L.1

theorem sum_good_succ_le (K : Γ → Act → O → ℝ) (hK0 : ∀ g σ o, 0 ≤ K g σ o)
    (good : Finset Γ) (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ g ∈ good, ∀ σ o, K g σ o ≤ c) :
    ∀ {N : ℕ} (L : Strat Γ Act O N), ∑ g ∈ good, succ K g L ≤ (c * Fintype.card O) ^ N
  | 0, L => by
      simp only [succ, pow_zero]
      rw [sum_ite_eq']; split_ifs <;> norm_num
  | N + 1, L => by
      simp only [succ]
      rw [sum_comm]
      calc ∑ o, ∑ g ∈ good, K g L.1 o * succ K g (L.2 o)
          ≤ ∑ o : O, c * ∑ g ∈ good, succ K g (L.2 o) := by
            refine sum_le_sum fun o _ => ?_
            rw [mul_sum]
            exact sum_le_sum fun g hg => mul_le_mul_of_nonneg_right (hc g hg _ _)
              (succ_nonneg K hK0 g _)
        _ ≤ ∑ o : O, c * (c * Fintype.card O) ^ N := by
            refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
              (sum_good_succ_le K hK0 good c hc0 hc (L.2 o)) hc0
        _ = (c * Fintype.card O) ^ (N + 1) := by
            rw [sum_const, card_univ, nsmul_eq_mul, pow_succ]; ring

theorem learner_bound (K : Γ → Act → O → ℝ) (hK0 : ∀ g σ o, 0 ≤ K g σ o)
    (hK1 : ∀ g σ, ∑ o, K g σ o ≤ 1) (good R : Finset Γ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ g ∈ good, ∀ σ o, K g σ o ≤ c) {N : ℕ} {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (Ls : Ω → Strat Γ Act O N) (a : ℝ)
    (ha : ∀ g ∈ R, a ≤ ∑ ω, μ ω * succ K g (Ls ω)) :
    a * R.card ≤ (c * Fintype.card O) ^ N + (R \ good).card := by
  have hω : ∀ ω, ∑ g ∈ R, succ K g (Ls ω) ≤ (c * Fintype.card O) ^ N + (R \ good).card := by
    intro ω
    rw [← sum_filter_add_sum_filter_not R (· ∈ good)]
    have h1 : ∑ g ∈ R.filter (· ∈ good), succ K g (Ls ω) ≤ (c * Fintype.card O) ^ N :=
      sum_good_succ_le K hK0 _ c hc0 (fun g hg => hc g (mem_filter.1 hg).2) (Ls ω)
    have h2 : ∑ g ∈ R.filter (· ∉ good), succ K g (Ls ω) ≤ (R \ good).card := by
      calc ∑ g ∈ R.filter (· ∉ good), succ K g (Ls ω) ≤ ∑ g ∈ R.filter (· ∉ good), (1 : ℝ) :=
            sum_le_sum fun g _ => succ_le_one K hK0 hK1 g (Ls ω)
        _ = (R \ good).card := by rw [sum_const, nsmul_one, sdiff_eq_filter]
    linarith
  calc a * R.card = ∑ g ∈ R, a := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ g ∈ R, ∑ ω, μ ω * succ K g (Ls ω) := sum_le_sum ha
    _ = ∑ ω, μ ω * ∑ g ∈ R, succ K g (Ls ω) := by rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ ω, μ ω * ((c * Fintype.card O) ^ N + (R \ good).card) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω ω) (hμ0 ω)
    _ = (c * Fintype.card O) ^ N + (R \ good).card := by rw [← sum_mul, hμ1, one_mul]

/-- Content: with `N = 0` rounds, the learner that outputs `g₀` meets the bound with equality
on `R = good = {g₀}` (`a = 1`). -/
theorem learner_bound_content (g₀ : Γ) :
    succ (O := O) (Act := Act) (fun _ _ _ => (0 : ℝ)) g₀ (N := 0) g₀ = 1 ∧
      (1 : ℝ) * ({g₀} : Finset Γ).card = ((0 : ℝ) * Fintype.card O) ^ 0 +
        (({g₀} : Finset Γ) \ {g₀}).card := by
  refine ⟨by simp [succ, Strat.out], by simp⟩

end GsAdaptive
