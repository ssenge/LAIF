import Mathlib

/-!
# Critical teacher temperature: the algebra of the threshold and of the two-prototype analysis

* `mode_unstable_iff`: the per-mode growth rate `(1/(K τ_s)) (ρ/τ_t - 1/τ_s)` is positive iff `τ_t < ρ τ_s`.
* `ema_det_neg_iff`: the determinant `a η (1/τ_s - ρ/τ_t)` of the EMA mode matrix is negative iff `τ_t < ρ τ_s`,
  for every EMA rate `η > 0`.
* `psi_scale_le`: if `φ` is antitone on `[0, ∞)`, then `ψ(b) = b φ(b)` satisfies `ψ(κ b) ≤ κ ψ(b)` for `κ ≥ 1`.
* `radial_neg`: on the collapse side `ρ κ ≤ 1` the radial drift `q ψ(κ b) - ψ(b)` is nonpositive for every
  Rayleigh quotient `q ≤ ρ`.
* `root_unique`: if `b ↦ g (κ b) / g b` is strictly antitone, the equation `ρ g (κ b) = g b` has at most one
  positive root.
-/

namespace DinoTemp

theorem mode_unstable_iff (K ts tt ρ : ℝ) (hK : 0 < K) (hs : 0 < ts) (ht : 0 < tt) :
    0 < (1 / (K * ts)) * (ρ / tt - 1 / ts) ↔ tt < ρ * ts := by
  have hKs : 0 < 1 / (K * ts) := by positivity
  rw [mul_pos_iff_of_pos_left hKs, sub_pos, div_lt_div_iff₀ hs ht, one_mul]

theorem ema_det_neg_iff (a η ts tt ρ : ℝ) (ha : 0 < a) (hη : 0 < η) (hs : 0 < ts) (ht : 0 < tt) :
    a * η * (1 / ts - ρ / tt) < 0 ↔ tt < ρ * ts := by
  have hpos : 0 < a * η := mul_pos ha hη
  constructor
  · intro h
    have h1 : 1 / ts - ρ / tt < 0 := by
      by_contra hc; push_neg at hc; nlinarith [mul_nonneg hpos.le hc]
    rw [sub_neg, div_lt_div_iff₀ hs ht, one_mul] at h1
    exact h1
  · intro h
    have h1 : 1 / ts - ρ / tt < 0 := by
      rw [sub_neg, div_lt_div_iff₀ hs ht, one_mul]; exact h
    exact mul_neg_of_pos_of_neg hpos h1

theorem psi_scale_le (φ : ℝ → ℝ) (hφ : AntitoneOn φ (Set.Ici 0)) (b κ : ℝ) (hb : 0 ≤ b) (hκ : 1 ≤ κ) :
    (κ * b) * φ (κ * b) ≤ κ * (b * φ b) := by
  have hkb : b ≤ κ * b := by nlinarith
  have h := hφ (Set.mem_Ici.mpr hb) (Set.mem_Ici.mpr (by nlinarith)) hkb
  have hk0 : 0 ≤ κ * b := by nlinarith
  calc (κ * b) * φ (κ * b) ≤ (κ * b) * φ b := mul_le_mul_of_nonneg_left h hk0
    _ = κ * (b * φ b) := by ring

theorem radial_neg (ψκ ψ1 q ρ κ : ℝ) (hψ : 0 ≤ ψκ) (hscale : ψκ ≤ κ * ψ1) (hq : q ≤ ρ) (hρ : 0 ≤ ρ)
    (hcoll : ρ * κ ≤ 1) (hψ1 : 0 ≤ ψ1) : q * ψκ - ψ1 ≤ 0 := by
  have h1 : q * ψκ ≤ ρ * ψκ := mul_le_mul_of_nonneg_right hq hψ
  have h2 : ρ * ψκ ≤ ρ * (κ * ψ1) := mul_le_mul_of_nonneg_left hscale hρ
  have h3 : ρ * (κ * ψ1) ≤ ψ1 := by
    have := mul_le_mul_of_nonneg_right hcoll hψ1; linarith [show ρ * (κ * ψ1) = ρ * κ * ψ1 by ring]
  linarith

theorem root_unique (g : ℝ → ℝ) (κ ρ : ℝ) (hg : ∀ b, 0 < b → 0 < g b)
    (hmono : StrictAntiOn (fun b => g (κ * b) / g b) (Set.Ioi 0))
    (b₁ b₂ : ℝ) (h₁ : 0 < b₁) (h₂ : 0 < b₂)
    (e₁ : ρ * g (κ * b₁) = g b₁) (e₂ : ρ * g (κ * b₂) = g b₂) : b₁ = b₂ := by
  have r₁ : ρ * (g (κ * b₁) / g b₁) = 1 := by
    rw [mul_div_assoc', e₁, div_self (hg b₁ h₁).ne']
  have r₂ : ρ * (g (κ * b₂) / g b₂) = 1 := by
    rw [mul_div_assoc', e₂, div_self (hg b₂ h₂).ne']
  have hρ : ρ ≠ 0 := by rintro rfl; simp at r₁
  have : g (κ * b₁) / g b₁ = g (κ * b₂) / g b₂ := by
    have := r₁.trans r₂.symm; exact mul_left_cancel₀ hρ this
  exact hmono.injOn (Set.mem_Ioi.mpr h₁) (Set.mem_Ioi.mpr h₂) this

/-- Non-vacuity of `mode_unstable_iff` and `ema_det_neg_iff`: at `τ_s = 0.1`, `ρ = 0.772` the boundary separates
`τ_t = 0.07` (unstable) from `τ_t = 0.08` (stable). -/
theorem threshold_nonvacuous :
    (0 < (1 / (2 * (1/10 : ℝ))) * ((772/1000) / (7/100) - 1 / (1/10))) ∧
    ¬ (0 < (1 / (2 * (1/10 : ℝ))) * ((772/1000) / (8/100) - 1 / (1/10))) := by
  constructor <;> norm_num

/-- Non-vacuity of `psi_scale_le`: `φ(b) = 1/(1+b)` is antitone on `[0, ∞)`, and at `b = 1`, `κ = 2` the inequality
is strict (`2/3 < 1`). -/
theorem psi_nonvacuous :
    AntitoneOn (fun b : ℝ => 1 / (1 + b)) (Set.Ici 0) ∧
    (2 * 1 : ℝ) * (1 / (1 + 2 * 1)) < 2 * (1 * (1 / (1 + 1))) := by
  refine ⟨fun x hx y hy hxy => ?_, by norm_num⟩
  simp only [Set.mem_Ici] at hx hy
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Non-vacuity of `radial_neg`: its hypotheses hold for `q = ρ = 1/2`, `κ = 3/2`, `ψ(κ b) = 3/4`, `ψ(b) = 1/2`
(with `ρ κ = 3/4 ≤ 1`), and there the drift is strictly negative. -/
theorem radial_nonvacuous :
    (0 : ℝ) ≤ 3/4 ∧ (3/4 : ℝ) ≤ 3/2 * (1/2) ∧ (1/2 : ℝ) ≤ 1/2 ∧ (0 : ℝ) ≤ 1/2 ∧ (1/2 : ℝ) * (3/2) ≤ 1 ∧
    (0 : ℝ) ≤ 1/2 ∧ (1/2 : ℝ) * (3/4) - 1/2 < 0 := by
  norm_num

/-- Non-vacuity of `root_unique`: `g(b) = b/(1+b)` with `κ = 2` has a strictly antitone ratio
`2(1+b)/(1+2b)` on `(0, ∞)`, and `ρ = 2/3` gives the root `b = 1/2`. -/
theorem root_nonvacuous :
    StrictAntiOn (fun b : ℝ => (2 * b / (1 + 2 * b)) / (b / (1 + b))) (Set.Ioi 0) ∧
    (2/3 : ℝ) * (2 * (1/2) / (1 + 2 * (1/2))) = (1/2) / (1 + 1/2) := by
  refine ⟨fun x hx y hy hxy => ?_, by norm_num⟩
  simp only [Set.mem_Ioi] at hx hy
  have ex : (2 * x / (1 + 2 * x)) / (x / (1 + x)) = 2 * (1 + x) / (1 + 2 * x) := by
    field_simp
  have ey : (2 * y / (1 + 2 * y)) / (y / (1 + y)) = 2 * (1 + y) / (1 + 2 * y) := by
    field_simp
  simp only [ex, ey]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end DinoTemp
