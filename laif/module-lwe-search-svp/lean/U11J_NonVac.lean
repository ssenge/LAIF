import U11J_Main

/-!
# Non-vacuity of the derivative hypothesis

A concrete model: `m = 1`, `N = 1`, the maps `M_t = e^{-t}` (so `Mdot M^{-1} = -1`), the sample
points `y in {0, 1}` with weights proportional to `exp(-pi (e^{-t} y)^2)`, and the acceptance
function `Phi(y) = 1 / (1 + y^2)`.  Here `F t = (1 + w/2) / (1 + w)` with `w = exp(-pi e^{-2t})`.
-/

open scoped BigOperators Matrix
open Set

namespace U11J

noncomputable section

/-- The weight `exp(-pi e^{-2t})` of the point `y = 1`. -/
def wt (t : ℝ) : ℝ := Real.exp (-Real.pi * Real.exp (-2 * t))

lemma wt_pos (t : ℝ) : 0 < wt t := Real.exp_pos _

/-- The sample `0`. -/
def p0 : Samp 1 1 := fun _ _ => 0
/-- The sample `e^{-t}`. -/
def p1 (t : ℝ) : Samp 1 1 := fun _ _ => Real.exp (-t)

/-- Expectation for the two-point model. -/
def ExM (t : ℝ) : (Samp 1 1 → ℝ) →ₗ[ℝ] ℝ :=
  (1 / (1 + wt t)) • LinearMap.proj p0 + (wt t / (1 + wt t)) • LinearMap.proj (p1 t)

/-- Acceptance function `Phi_t(g) = Phi(M_t^{-1} g)` with `Phi(y) = 1/(1+y^2)`. -/
def PhiM (t : ℝ) (g : Samp 1 1) : ℝ := 1 / (1 + (Real.exp t * g 0 0) ^ 2)

lemma ExM_apply (t : ℝ) (f : Samp 1 1 → ℝ) :
    ExM t f = (1 / (1 + wt t)) * f p0 + (wt t / (1 + wt t)) * f (p1 t) := by
  simp [ExM]

lemma tauM (g : Samp 1 1) : tauTot (-1 : Matrix (Fin 1) (Fin 1) ℝ) g = -(2 * Real.pi) * (g 0 0) ^ 2 := by
  simp [tauTot, Matrix.neg_mulVec, dotProduct]; ring

lemma PhiM_p0 (t : ℝ) : PhiM t p0 = 1 := by simp [PhiM, p0]

lemma PhiM_p1 (t : ℝ) : PhiM t (p1 t) = 1 / 2 := by
  have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  simp only [PhiM, p1, this]; norm_num

lemma F_eq (t : ℝ) : ExM t (PhiM t) = (1 + wt t / 2) / (1 + wt t) := by
  rw [ExM_apply, PhiM_p0, PhiM_p1]
  have := (wt_pos t).le
  field_simp

lemma hasDerivAt_wt (t : ℝ) :
    HasDerivAt wt (2 * Real.pi * Real.exp (-2 * t) * wt t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have h2 := (h1.exp).const_mul (-Real.pi)
  have h3 := h2.exp
  have hw : wt = fun x => Real.exp (-Real.pi * Real.exp (-2 * x)) := rfl
  rw [hw]
  refine h3.congr_deriv ?_
  simp only [wt]; ring

lemma contDiff_wt : ContDiff ℝ 1 wt := by
  unfold wt; fun_prop

lemma contDiff_F : ContDiff ℝ 1 (fun t => ExM t (PhiM t)) := by
  have : (fun t => ExM t (PhiM t)) = fun t => (1 + wt t / 2) / (1 + wt t) := funext F_eq
  rw [this]
  refine ContDiff.div (contDiff_const.add (contDiff_wt.div_const 2)) (contDiff_const.add contDiff_wt) fun t => ?_
  have := wt_pos t; positivity

/-- The derivative hypothesis holds in the two-point model. -/
theorem lemma57_model : Lemma57 ExM (fun _ => (-1 : Matrix (Fin 1) (Fin 1) ℝ)) PhiM := by
  refine ⟨contDiff_F, fun t => ?_⟩
  have hw := hasDerivAt_wt t
  have hp := wt_pos t
  have hd : HasDerivAt (fun s => (1 + wt s / 2) / (1 + wt s))
      ((((2 * Real.pi * Real.exp (-2 * t) * wt t) / 2) * (1 + wt t) -
        (1 + wt t / 2) * (2 * Real.pi * Real.exp (-2 * t) * wt t)) / (1 + wt t) ^ 2) t := by
    have a := (hw.div_const 2).const_add 1
    have b := hw.const_add 1
    exact a.div b (by positivity)
  have e : (fun s => ExM s (PhiM s)) = fun s => (1 + wt s / 2) / (1 + wt s) := funext F_eq
  rw [e]
  convert hd using 1
  have hE : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [← Real.exp_nat_mul]; ring_nf
  rw [F_eq, ExM_apply, ExM_apply]
  simp only [tauM, p0, p1, hE, PhiM, Pi.zero_apply]
  have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  simp only [this]
  field_simp
  ring

/-- Positivity of `F` in the model. -/
lemma F_pos (t : ℝ) : 0 < ExM t (PhiM t) := by
  rw [F_eq]; have := wt_pos t; positivity

/-- Non-vacuity of the slot theorem: in the model all hypotheses hold, and the theorem gives the
logarithmic derivative on `[0, H]`. -/
theorem deriv_slot_model {H : ℝ} (hH : 0 ≤ H) :
    (∀ μ ∈ Icc 0 H, HasDerivAt (fun s => Real.log (ExM s (PhiM s)))
        (Matrix.trace ((1 : Matrix (Fin 1) (Fin 1) ℝ) * Gam (ExM μ) (PhiM μ))) μ) :=
  (deriv_slot (Ei := 1) lemma57_model hH fun μ _ => F_pos μ).1

/-- Without `F > 0` the logarithmic derivative claim fails: for `Phi = 0` the derivative hypothesis
holds trivially, `ln F = 0`, but `tr(Gamma) = - 2 pi E[g^2] = -2 pi w/(1+w) < 0` at `t = 0`
(`w = e^{-pi} ~ 0.0432`, so `tr Gamma ~ -0.26`), not equal to the derivative `0`. -/
theorem lemma57_zero :
    Lemma57 ExM (fun _ => (-1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun (_ : ℝ) (_ : Samp 1 1) => (0 : ℝ)) := by
  have e : ∀ t, ExM t ((fun (_ : ℝ) (_ : Samp 1 1) => (0 : ℝ)) t) = 0 :=
    fun t => (ExM t).map_zero
  have e2 : ∀ t, ExM t (fun g => (fun (_ : ℝ) (_ : Samp 1 1) => (0 : ℝ)) t g *
      tauTot (-1 : Matrix (Fin 1) (Fin 1) ℝ) g) = 0 :=
    fun t => by simp only [zero_mul]; exact (ExM t).map_zero
  refine ⟨?_, fun t => ?_⟩
  · have : (fun t => ExM t ((fun (_ : ℝ) (_ : Samp 1 1) => (0 : ℝ)) t)) = fun _ => 0 := funext e
    rw [this]; exact contDiff_const
  · have : (fun s => ExM s ((fun (_ : ℝ) (_ : Samp 1 1) => (0 : ℝ)) s)) = fun _ => 0 := funext e
    rw [this, e, e2]
    simpa using hasDerivAt_const t (0 : ℝ)

theorem fails_without_pos :
    ¬ HasDerivAt (fun s => Real.log (ExM s ((fun (_ : ℝ) (_ : Samp 1 1) => (0 : ℝ)) s)))
        (Matrix.trace ((1 : Matrix (Fin 1) (Fin 1) ℝ) *
          Gam (ExM 0) ((fun (_ : ℝ) (_ : Samp 1 1) => (0 : ℝ)) 0))) 0 := by
  intro h
  have hf : (fun s => Real.log (ExM s ((fun (_ : ℝ) (_ : Samp 1 1) => (0 : ℝ)) s))) =
      fun _ => 0 := funext fun s => by
    have : ExM s ((fun (_ : ℝ) (_ : Samp 1 1) => (0 : ℝ)) s) = 0 := (ExM s).map_zero
    rw [this, Real.log_zero]
  rw [hf] at h
  have h1 := h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hw := wt_pos 0
  simp only [Matrix.one_mul, Matrix.trace, Matrix.diag, Gam, Matrix.of_apply,
    Fin.sum_univ_one] at h1
  have e : ((ExM 0) fun g => Smat g 0 0) = wt 0 / (1 + wt 0) := by
    rw [ExM_apply]
    simp [Smat, p0, p1]
  have e0 : ((ExM 0) fun g => (fun (_ : ℝ) (_ : Samp 1 1) => (0 : ℝ)) 0 g * Smat g 0 0) = 0 := by
    simp only [zero_mul]; exact (ExM 0).map_zero
  have e1 : ExM 0 ((fun (_ : ℝ) (_ : Samp 1 1) => (0 : ℝ)) 0) = 0 := (ExM 0).map_zero
  rw [e, e0, e1] at h1
  have hp := Real.pi_pos
  have : 0 < wt 0 / (1 + wt 0) := div_pos hw (by linarith)
  simp at h1
  rcases h1 with h1 | h1 <;> linarith

end

end U11J
