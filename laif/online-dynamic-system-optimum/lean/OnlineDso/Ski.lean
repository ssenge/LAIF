import Mathlib

/-!
# Online routing against the dynamic system optimum: analytic steps

Steps of `laif/online-dynamic-system-optimum`, in units δ = 1 and C = e/(e - 1):
the per-cohort cost identity and the move weights of the rule of Theorem 2, and the comparison steps of the
lower bound of Theorem 1 (head bound on [0, 1], tail growth on [1, ∞), exponential against quadratic growth,
and the final inequality c ≥ e/(e - 1)).
-/

namespace OnlineDso

open Real intervalIntegral

/-- Surviving fraction at age `a` under the rule of Theorem 2. -/
noncomputable def S (a : ℝ) : ℝ := (exp 1 - exp a) / (exp 1 - 1)

lemma e_sub_one_pos : 0 < exp 1 - 1 := by
  have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith

lemma S_zero : S 0 = 1 := by
  unfold S; rw [Real.exp_zero]; exact div_self (ne_of_gt e_sub_one_pos)

lemma S_one : S 1 = 0 := by unfold S; simp

lemma S_nonneg {a : ℝ} (ha : a ≤ 1) : 0 ≤ S a := by
  unfold S; exact div_nonneg (by linarith [Real.exp_le_exp.mpr ha]) e_sub_one_pos.le

/-- Per-cohort cost: renting the surviving fraction up to age `L` and moving the rest costs `C L`. -/
theorem cohort_cost (L : ℝ) :
    (∫ a in (0:ℝ)..L, S a) + (1 - S L) = exp 1 / (exp 1 - 1) * L := by
  have hne := ne_of_gt e_sub_one_pos
  have hint : (∫ a in (0:ℝ)..L, S a) = (exp 1 * L - (exp L - 1)) / (exp 1 - 1) := by
    unfold S
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
      (Real.continuous_exp.intervalIntegrable _ _), integral_exp, intervalIntegral.integral_const]
    simp [Real.exp_zero]; ring
  rw [hint]; unfold S; field_simp; ring

/-- The move rate weights `e^a/(e - 1)` on `[0, 1]` integrate to one. -/
theorem move_weights : (∫ a in (0:ℝ)..1, exp a / (exp 1 - 1)) = 1 := by
  rw [intervalIntegral.integral_div, integral_exp, Real.exp_zero]
  exact div_self (ne_of_gt e_sub_one_pos)

lemma hasDerivAt_exp_one_sub (T : ℝ) : HasDerivAt (fun x => exp (1 - x)) (-exp (1 - T)) T := by
  have := ((hasDerivAt_id T).const_sub 1).exp
  exact this.congr_deriv (by simp)

/-- Head bound of Theorem 1: `g' ≥ g + T - c T²/2` on `[0, 1]` and `g 0 = 0` give
`g 1 ≥ (e - 2) - c (2e - 5)/2`. -/
theorem head_bound (c : ℝ) (g g' : ℝ → ℝ) (hg0 : g 0 = 0) (hd : ∀ T, HasDerivAt g (g' T) T)
    (hineq : ∀ T ∈ Set.Icc (0:ℝ) 1, g T + T - c * T ^ 2 / 2 ≤ g' T) :
    exp 1 - 2 - c * (2 * exp 1 - 5) / 2 ≤ g 1 := by
  set F : ℝ → ℝ := fun T => exp (1 - T) * (-(T + 1) + c * (T ^ 2 + 2 * T + 2) / 2) with hF
  set φ : ℝ → ℝ := fun T => g T * exp (1 - T) - F T with hφ
  have hφd : ∀ T, HasDerivAt φ (exp (1 - T) * (g' T - g T - (T - c * T ^ 2 / 2))) T := by
    intro T
    have h1 := hasDerivAt_exp_one_sub T
    have h2 : HasDerivAt (fun T : ℝ => -(T + 1) + c * (T ^ 2 + 2 * T + 2) / 2) (-1 + c * (2 * T + 2) / 2) T := by
      have hq : HasDerivAt (fun T : ℝ => T ^ 2) (2 * T) T := by simpa using hasDerivAt_pow 2 T
      have hl : HasDerivAt (fun T : ℝ => T ^ 2 + 2 * T + 2) (2 * T + 2 * 1) T :=
        (hq.add ((hasDerivAt_id' T).const_mul 2)).add_const 2
      have hr : HasDerivAt (fun T : ℝ => c * (T ^ 2 + 2 * T + 2) / 2) (c * (2 * T + 2 * 1) / 2) T :=
        (hl.const_mul c).div_const 2
      have h3 := ((hasDerivAt_id' T).add_const 1).neg.add hr
      exact h3.congr_deriv (by ring)
    exact (((hd T).mul h1).sub (h1.mul h2)).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun T _ => (hφd T).continuousAt.continuousWithinAt
    · exact fun T _ => (hφd T).differentiableAt.differentiableWithinAt
    · intro T hT
      rw [interior_Icc] at hT
      rw [(hφd T).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hineq T (Set.Ioo_subset_Icc_self hT)])
  have h := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [hφ, hF, hg0, sub_zero, sub_self, Real.exp_zero] at h
  nlinarith [h]

/-- Tail growth of Theorem 1: with `P T = (c - 1) T + c/2 - 1`, `g' ≥ g - ((c - 1) T - c/2)` on `[1, ∞)`
gives `g T ≥ P T + (g 1 - P 1) e^{T - 1}`. -/
theorem tail_growth (c : ℝ) (g g' : ℝ → ℝ) (hd : ∀ T, HasDerivAt g (g' T) T)
    (hineq : ∀ T, 1 ≤ T → g T - ((c - 1) * T - c / 2) ≤ g' T) (T : ℝ) (hT : 1 ≤ T) :
    (c - 1) * T + c / 2 - 1 + (g 1 - ((c - 1) * 1 + c / 2 - 1)) * exp (T - 1) ≤ g T := by
  set P : ℝ → ℝ := fun T => (c - 1) * T + c / 2 - 1 with hPdef
  set φ : ℝ → ℝ := fun T => (g T - P T) * exp (1 - T) with hφ
  have hφd : ∀ T, HasDerivAt φ (exp (1 - T) * (g' T - (c - 1) - (g T - P T))) T := by
    intro T
    have h1 := hasDerivAt_exp_one_sub T
    have hP : HasDerivAt P (c - 1) T :=
      ((((hasDerivAt_id' T).const_mul (c - 1)).add_const (c / 2)).sub_const 1).congr_deriv (by ring)
    exact (((hd T).sub hP).mul h1).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hmono : MonotoneOn φ (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun T _ => (hφd T).continuousAt.continuousWithinAt
    · exact fun T _ => (hφd T).differentiableAt.differentiableWithinAt
    · intro T hT
      rw [interior_Ici] at hT
      rw [(hφd T).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have := hineq T (le_of_lt hT); simp only [hPdef]; linarith
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
  simp only [hφ, sub_self, Real.exp_zero, mul_one] at h
  have hE : exp (1 - T) * exp (T - 1) = 1 := by rw [← Real.exp_add]; simp
  have key : (g 1 - P 1) * exp (T - 1) ≤ g T - P T := by
    have := mul_le_mul_of_nonneg_right h (Real.exp_pos (T - 1)).le
    calc (g 1 - P 1) * exp (T - 1) ≤ (g T - P T) * exp (1 - T) * exp (T - 1) := this
      _ = g T - P T := by rw [mul_assoc, hE, mul_one]
  simp only [hPdef] at key
  linarith

/-- Exponential against quadratic growth: if `g T ≤ T²/2` for all `T ≥ 1` and `c ≥ 0`, the tail bound forces
`g 1 ≤ P 1 = 3c/2 - 2`. -/
theorem tail_forces (c : ℝ) (hc : 0 ≤ c) (g : ℝ → ℝ) (hq : ∀ T, 1 ≤ T → g T ≤ T ^ 2 / 2)
    (htail : ∀ T, 1 ≤ T → (c - 1) * T + c / 2 - 1 + (g 1 - ((c - 1) * 1 + c / 2 - 1)) * exp (T - 1) ≤ g T) :
    g 1 ≤ 3 * c / 2 - 2 := by
  by_contra hcon
  push_neg at hcon
  set a := g 1 - (3 * c / 2 - 2) with ha
  have hapos : 0 < a := by linarith
  set x : ℝ := max 1 (60 / a)
  have hx1 : 1 ≤ x := le_max_left _ _
  have hxa : 60 / a ≤ x := le_max_right _ _
  have hax : 60 ≤ a * x := by
    have := (div_le_iff₀ hapos).mp hxa; linarith
  have hexp : x ^ 3 / 6 ≤ exp x := by
    have := Real.pow_div_factorial_le_exp (x := x) (by linarith) 3
    simpa [Nat.factorial] using this
  have h1 := htail (1 + x) (by linarith)
  have h2 := hq (1 + x) (by linarith)
  have hsub : (1 + x) - 1 = x := by ring
  rw [hsub] at h1
  have hP1 : g 1 - ((c - 1) * 1 + c / 2 - 1) = a := by rw [ha]; ring
  rw [hP1] at h1
  have hbig : a * (x ^ 3 / 6) ≤ a * exp x := mul_le_mul_of_nonneg_left hexp hapos.le
  have hx3 : 10 * x ^ 2 ≤ a * (x ^ 3 / 6) := by
    have : a * (x ^ 3 / 6) = (a * x) * x ^ 2 / 6 := by ring
    rw [this]; nlinarith [sq_nonneg x]
  nlinarith [hc, hx1, sq_nonneg x]

/-- Final inequality of Theorem 1: the head and tail bounds together force `c ≥ e/(e - 1)`. -/
theorem ratio_ge (c : ℝ) (h : exp 1 - 2 - c * (2 * exp 1 - 5) / 2 ≤ 3 * c / 2 - 2) :
    exp 1 / (exp 1 - 1) ≤ c := by
  rw [div_le_iff₀ e_sub_one_pos]; linarith

/-- Non-vacuity: `S` is not constant; the hypotheses of `head_bound` hold for the path that queues all excess
(`g T = T²/2`, ratio `c = 2`); the hypothesis of `ratio_ge` holds for `c = 2`. -/
theorem nonvacuous_ski : S 0 ≠ S 1 ∧
    (∃ g g' : ℝ → ℝ, g 0 = 0 ∧ (∀ T, HasDerivAt g (g' T) T) ∧
      ∀ T ∈ Set.Icc (0:ℝ) 1, g T + T - 2 * T ^ 2 / 2 ≤ g' T) ∧
    exp 1 - 2 - 2 * (2 * exp 1 - 5) / 2 ≤ 3 * 2 / 2 - 2 := by
  refine ⟨by rw [S_zero, S_one]; norm_num, ⟨fun T => T ^ 2 / 2, fun T => T, by simp, ?_, ?_⟩, ?_⟩
  · intro T; simpa using ((hasDerivAt_id T).pow 2).div_const 2
  · intro T _; nlinarith [sq_nonneg T]
  · have := Real.add_one_le_exp (1:ℝ); linarith

end OnlineDso
