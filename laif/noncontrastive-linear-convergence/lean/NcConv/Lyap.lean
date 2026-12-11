import NcConv.DLaw

/-!
# The stop-gradient flow with scalar input: a Lyapunov function

For a scalar input (`m = 1`) the encoder is a vector `a`, and on the balanced set `D = 0` of `gap_law` the predictor
is `B = w âᵀ` with `|w| = |a|` (`â = a / |a|`). With `Σ = ρ`, `Σyx = τ`, `q = |a|²`, `p = w ⬝ a`, `r = √q` and
`s = p / r`, the flow reads

  `a' = (-ρ q + τ s - λ) a`,   `w' = -(ρ q + λ) w + τ r a`.

* `lyap_deriv`: `u = p / q` satisfies `u' = τ r (1 - u²)`.
* `abs_u_le`: `|u| ≤ 1` on the balanced set.
* `lyap_mono`: for `τ ≥ 0`, `u` is nondecreasing along every solution.
* `lyap_nonvacuous`: a solution with `τ > 0` exists, and the rate `τ r (1 - u²)` is positive off `|u| = 1`.
-/

set_option linter.unusedSectionVars false

open Matrix

namespace NcConv

variable {n : Type*} [Fintype n]

lemma hasDerivAt_dot {a b : ℝ → n → ℝ} {a' b' : n → ℝ} {t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun s => a s ⬝ᵥ b s) (a' ⬝ᵥ b t + a t ⬝ᵥ b') t := by
  have hai := hasDerivAt_pi.1 ha
  have hbi := hasDerivAt_pi.1 hb
  simp only [dotProduct]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hai i).fun_mul (hbi i)

/-- The growth rate `-ρ q + τ s - λ` of the encoder. -/
noncomputable def kA (rho tau lam : ℝ) (a w : n → ℝ) : ℝ :=
  -rho * (a ⬝ᵥ a) + tau * (w ⬝ᵥ a) / Real.sqrt (a ⬝ᵥ a) - lam

/-- The predictor field `-(ρ q + λ) w + τ r a`. -/
noncomputable def fieldW (rho tau lam : ℝ) (a w : n → ℝ) : n → ℝ :=
  (-(rho * (a ⬝ᵥ a) + lam)) • w + (tau * Real.sqrt (a ⬝ᵥ a)) • a

/-- Solutions of the reduced flow on the balanced set. -/
def IsRed (rho tau lam : ℝ) (a w : ℝ → n → ℝ) : Prop :=
  ∀ t, HasDerivAt a (kA rho tau lam (a t) (w t) • a t) t ∧ HasDerivAt w (fieldW rho tau lam (a t) (w t)) t

/-- The Lyapunov function `u = (w ⬝ a) / |a|²`. -/
noncomputable def lyapU (a w : ℝ → n → ℝ) (t : ℝ) : ℝ := (w t ⬝ᵥ a t) / (a t ⬝ᵥ a t)

lemma dot_self_pos {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simpa using (dotProduct_self_star_pos_iff (v := v)).2 hv

lemma lyap_alg (rho tau lam p r : ℝ) (hr : 0 < r) :
    ((-(rho * r ^ 2 + lam) * p + tau * r * r ^ 2 + (-rho * r ^ 2 + tau * p / r - lam) * p) * r ^ 2
      - p * ((-rho * r ^ 2 + tau * p / r - lam) * r ^ 2 + (-rho * r ^ 2 + tau * p / r - lam) * r ^ 2))
      / (r ^ 2) ^ 2 = tau * r * (1 - (p / r ^ 2) ^ 2) := by
  field_simp
  ring

/-- **Lyapunov identity.** Along the reduced flow, `u' = τ r (1 - u²)`. -/
theorem lyap_deriv {rho tau lam : ℝ} {a w : ℝ → n → ℝ} (h : IsRed rho tau lam a w) (ha0 : ∀ t, a t ≠ 0)
    (t : ℝ) : HasDerivAt (lyapU a w)
      (tau * Real.sqrt (a t ⬝ᵥ a t) * (1 - lyapU a w t ^ 2)) t := by
  obtain ⟨ha, hw⟩ := h t
  have hq0 := dot_self_pos (ha0 t)
  have hd := (hasDerivAt_dot hw ha).fun_div (hasDerivAt_dot ha ha) hq0.ne'
  refine hd.congr_deriv ?_
  simp only [fieldW, kA, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, lyapU]
  set q := a t ⬝ᵥ a t
  set p := w t ⬝ᵥ a t
  have hr : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hqr : q = Real.sqrt q ^ 2 := (Real.sq_sqrt hq0.le).symm
  generalize Real.sqrt q = r at hr hqr ⊢
  clear_value p q
  subst hqr
  exact lyap_alg rho tau lam p r hr

/-- On the balanced set `|w| = |a|`, the Lyapunov function lies in `[-1, 1]` (Cauchy-Schwarz). -/
lemma abs_u_le {a w : n → ℝ} (ha : a ≠ 0) (hbal : w ⬝ᵥ w = a ⬝ᵥ a) : ((w ⬝ᵥ a) / (a ⬝ᵥ a)) ^ 2 ≤ 1 := by
  have hq := dot_self_pos ha
  have cs : (w ⬝ᵥ a) ^ 2 ≤ (w ⬝ᵥ w) * (a ⬝ᵥ a) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w a
  rw [div_pow, div_le_one (by positivity)]
  nlinarith [cs, hbal]

/-- **Monotonicity.** For `τ ≥ 0`, along every solution of the reduced flow on the balanced set, `u` is
nondecreasing. -/
theorem lyap_mono {rho tau lam : ℝ} {a w : ℝ → n → ℝ} (h : IsRed rho tau lam a w) (ha0 : ∀ t, a t ≠ 0)
    (hbal : ∀ t, w t ⬝ᵥ w t = a t ⬝ᵥ a t) (htau : 0 ≤ tau) : Monotone (lyapU a w) := by
  have hd := lyap_deriv h ha0
  refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv]
  have := abs_u_le (ha0 t) (hbal t)
  have : 0 ≤ 1 - lyapU a w t ^ 2 := by simp only [lyapU]; linarith
  positivity

/-- The hypotheses of `lyap_mono` hold with `τ > 0`: for `ρ = 1`, `τ = 3`, `λ = 2` the constant state `a = w = 1`
in dimension one (a point of the attracting sphere of radius 1) solves the reduced flow. The rate `τ r (1 - u²)` is
positive whenever `τ > 0`, `a ≠ 0` and `u² < 1`, so `u` increases strictly off `|u| = 1`. -/
theorem lyap_nonvacuous :
    (∃ a w : ℝ → Fin 1 → ℝ, IsRed 1 3 2 a w ∧ (∀ t, a t ≠ 0) ∧ (∀ t, w t ⬝ᵥ w t = a t ⬝ᵥ a t)) ∧
    ∀ (tau : ℝ) (a w : n → ℝ), 0 < tau → a ≠ 0 → ((w ⬝ᵥ a) / (a ⬝ᵥ a)) ^ 2 < 1 →
      0 < tau * Real.sqrt (a ⬝ᵥ a) * (1 - ((w ⬝ᵥ a) / (a ⬝ᵥ a)) ^ 2) := by
  refine ⟨⟨fun _ => 1, fun _ => 1, fun t => ⟨?_, ?_⟩, fun _ => one_ne_zero, fun _ => rfl⟩, ?_⟩
  · have : kA 1 3 2 (1 : Fin 1 → ℝ) 1 • (1 : Fin 1 → ℝ) = 0 := by
      simp [kA, dotProduct]; norm_num
    rw [this]; exact hasDerivAt_const t _
  · have : fieldW 1 3 2 (1 : Fin 1 → ℝ) 1 = 0 := by
      ext i; simp [fieldW, dotProduct]; norm_num
    rw [this]; exact hasDerivAt_const t _
  · intro tau a w ht ha hu
    have := Real.sqrt_pos.2 (dot_self_pos ha)
    have : 0 < 1 - ((w ⬝ᵥ a) / (a ⬝ᵥ a)) ^ 2 := by linarith
    positivity

end NcConv
