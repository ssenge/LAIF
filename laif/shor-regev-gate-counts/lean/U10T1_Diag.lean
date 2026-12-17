import Mathlib

/-!
# Slow growth of the template index

If for every template index `j ≥ 1` a size bound `A_j n (log n)^{1/2 + 1/(j+2)} log log n` holds for
all `n ≥ N_j`, with constants `A_j, N_j` that are not controlled in `j`, then there is a single
function `ε(n) → 0` with size bound `n (log n)^{1/2 + ε(n)}` for all large `n`.
-/

namespace U10T1

open Real Filter Topology

/-- Binary logarithm of a natural number. -/
noncomputable def lg (n : ℕ) : ℝ := Real.logb 2 (n : ℝ)

/-- Exponent `1/2 + 1/(j+2)` of the logarithm for template `j`. -/
noncomputable def theta (j : ℕ) : ℝ := 1 / 2 + 1 / ((j : ℝ) + 2)

lemma lg_tendsto : Tendsto (fun n : ℕ => lg n) atTop atTop :=
  (Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp tendsto_natCast_atTop_atTop

lemma ev_rpow_ge {δ : ℝ} (hδ : 0 < δ) (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ (lg n) ^ δ :=
  (((tendsto_rpow_atTop hδ).comp lg_tendsto).eventually_ge_atTop B)

lemma ev_loglog_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.logb 2 (lg n) ≤ (lg n) ^ δ := by
  have h1 := (isLittleO_log_rpow_atTop hδ).def (c := Real.log 2) (Real.log_pos (by norm_num))
  have h2 : ∀ᶠ y : ℝ in atTop, Real.logb 2 y ≤ y ^ δ := by
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with y hy hy1
    have hy0 : 0 ≤ y := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hy1), Real.norm_of_nonneg (Real.rpow_nonneg hy0 _)] at hy
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    linarith
  exact lg_tendsto.eventually h2

/-- The diagonal choice. -/
theorem diag (Q : ℕ → ℕ → Prop)
    (h : ∀ j : ℕ, 1 ≤ j → ∃ A : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ s : ℕ, Q n s ∧
      (s : ℝ) ≤ A * n * (lg n) ^ (theta j) * Real.logb 2 (lg n)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ n0 : ℕ, ∀ n ≥ n0, ∃ s : ℕ, Q n s ∧
      (s : ℝ) ≤ n * (lg n) ^ (1 / 2 + ε n) := by
  -- index shift: template j+1
  have key : ∀ j : ℕ, ∃ m : ℕ, ∀ n ≥ m, 2 ≤ lg n ∧ ∃ A : ℝ, ∃ s : ℕ, Q n s ∧
      A ≤ (lg n) ^ (1 / ((j : ℝ) + 3)) ∧ Real.logb 2 (lg n) ≤ (lg n) ^ (1 / ((j : ℝ) + 3)) ∧
      (s : ℝ) ≤ A * n * (lg n) ^ (theta (j + 1)) * Real.logb 2 (lg n) := by
    intro j
    obtain ⟨A, N, hN⟩ := h (j + 1) (by omega)
    have hδ : 0 < 1 / ((j : ℝ) + 3) := by positivity
    have e1 := ev_rpow_ge hδ A
    have e2 := ev_loglog_le hδ
    have e3 := lg_tendsto.eventually_ge_atTop 2
    obtain ⟨m, hm⟩ := eventually_atTop.mp ((eventually_ge_atTop N).and (e1.and (e2.and e3)))
    refine ⟨m, fun n hn => ?_⟩
    obtain ⟨hnN, h1, h2, h3⟩ := hm n hn
    obtain ⟨s, hs, hsb⟩ := hN n hnN
    exact ⟨h3, A, s, hs, h1, h2, hsb⟩
  choose m hm using key
  set J : ℕ → ℕ := fun n => Nat.findGreatest (fun j => m j ≤ n) n with hJ
  refine ⟨fun n => 3 / ((J n : ℝ) + 3), ?_, m 0, ?_⟩
  · have hJt : Tendsto J atTop atTop := by
      refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨max (m b) b, fun n hn => ?_⟩
      exact Nat.le_findGreatest (le_trans (le_max_right _ _) hn) (le_trans (le_max_left _ _) hn)
    have : Tendsto (fun n => (J n : ℝ) + 3) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hJt)
    exact tendsto_const_nhds.div_atTop this
  · intro n hn
    have hmJ : m (J n) ≤ n :=
      Nat.findGreatest_spec (P := fun j => m j ≤ n) (m := 0) (Nat.zero_le _) hn
    obtain ⟨h2, A, s, hs, hA, hll, hsb⟩ := hm (J n) n hmJ
    refine ⟨s, hs, ?_⟩
    set x := lg n with hx
    set δ : ℝ := 1 / ((J n : ℝ) + 3) with hδ
    have hx0 : 0 < x := by linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hθ : theta (J n + 1) = 1 / 2 + δ := by
      simp only [theta, hδ]; push_cast; ring_nf
    have hll0 : 0 ≤ Real.logb 2 x := by
      apply Real.logb_nonneg (by norm_num); linarith
    rw [hθ] at hsb
    have h1 : A * n * x ^ (1 / 2 + δ) ≤ x ^ δ * n * x ^ (1 / 2 + δ) := by gcongr
    have h3 : (s : ℝ) ≤ x ^ δ * n * x ^ (1 / 2 + δ) * x ^ δ := by
      refine hsb.trans (mul_le_mul h1 hll hll0 ?_)
      positivity
    have h4 : x ^ δ * n * x ^ (1 / 2 + δ) * x ^ δ = n * x ^ (1 / 2 + 3 / ((J n : ℝ) + 3)) := by
      have e : x ^ ((1 / 2 + δ) + δ + δ) = x ^ δ * x ^ (1 / 2 + δ) * x ^ δ := by
        rw [Real.rpow_add hx0, Real.rpow_add hx0]; ring
      rw [show (1 : ℝ) / 2 + 3 / ((J n : ℝ) + 3) = (1 / 2 + δ) + δ + δ by simp only [hδ]; ring, e]
      ring
    linarith

end U10T1
