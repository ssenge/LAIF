import U11Y_Main

/-!
# Non-vacuity of the slot segment bridge

For every geometry there is a rotation datum (the quarter turn of the slot plane). For `N = 2`, with
the trivial family (acceptance function constant `1`, expectation functional the evaluation at
`0`), the hypotheses of the derivative formula, of positivity, of continuity and of commutation
all hold; the slot model is then the zero model, and the segment is not decodable. So the gap
hypothesis cannot be dropped.
-/

noncomputable section

open Real MeasureTheory Set

namespace U11Y
open U11G

/-- Every geometry has a rotation datum: the quarter turn of the slot plane, extended by the
identity. -/
def quarterRot {n N : ℕ} (G : Geom n N) : RotData G where
  R := quarter (vec 0 G.a : ES n N) (vec 0 G.b)
  c := 0
  s := 1
  hs := one_ne_zero
  hcs := by norm_num
  hRa := quarter_a (by rw [Geom.norm_vec0]; exact G.ha) (by rw [Geom.inner_vec0]; exact G.hab)
  hRb := by
    have := quarter_b (a := (vec 0 G.a : ES n N)) (by rw [Geom.norm_vec0]; exact G.hb)
      (by rw [Geom.inner_vec0]; exact G.hab)
    simpa using this
  hRR := quarter_adjoint_mul (by rw [Geom.norm_vec0]; exact G.ha)
    (by rw [Geom.norm_vec0]; exact G.hb) (by rw [Geom.inner_vec0]; exact G.hab)

/-- The geometry for `n = 0`, `N = 2`: the slot plane is all of `R^2`. -/
def G0 : Geom 0 2 where
  a := EuclideanSpace.single 0 1
  b := EuclideanSpace.single 1 1
  ha := by simp
  hb := by simp
  hab := by simp [EuclideanSpace.inner_single_left]
  hN := by norm_num
  Vi := ⊥
  u0 := 0
  ip0 := 0
  hT := by simp

/-- Trivial expectation functionals: evaluation at the sample `0`. -/
def Ex0 : ℝ → (U11J.Samp 1 (dimE 0 2) → ℝ) →ₗ[ℝ] ℝ := fun _ => LinearMap.proj 0

/-- Trivial acceptance functions: the constant `1`. -/
def Φ0 : ℝ → U11J.Samp 1 (dimE 0 2) → ℝ := fun _ _ => 1

theorem Gam0 (μ : ℝ) : U11J.Gam (Ex0 μ) (Φ0 μ) = 0 := by
  ext a c
  simp [U11J.Gam, Ex0, Φ0]

theorem h57_0 : U11J.Lemma57 Ex0 (fun _ => -(mat (bE 0 2) G0.Ei)) Φ0 := by
  have hc : (fun t => Ex0 t (Φ0 t)) = fun _ => (1 : ℝ) := by funext t; simp [Ex0, Φ0]
  refine ⟨by rw [hc]; exact contDiff_const, fun t => ?_⟩
  rw [hc]
  have : Ex0 t (Φ0 t) * Ex0 t (U11J.tauTot (-(mat (bE 0 2) G0.Ei))) -
      Ex0 t (fun g => Φ0 t g * U11J.tauTot (-(mat (bE 0 2) G0.Ei)) g) = 0 := by
    simp [Ex0, Φ0]
  rw [this]
  exact hasDerivAt_const _ _

theorem hpos_0 : ∀ μ ∈ Icc 0 (hh 2), 0 < Ex0 μ (Φ0 μ) := fun μ _ => by simp [Ex0, Φ0]

theorem GamCLM0 (μ : ℝ) : GamCLM Ex0 Φ0 μ = 0 := by
  simp [GamCLM, Gam0, ofMat]

/-- The slot model of the trivial segment. -/
def M0 : SlotModel 0 2 :=
  slotModelOfSegment G0 (quarterRot G0) Ex0 Φ0 h57_0 hpos_0 (SlotModel.hh_pos (le_refl 2)).le
    (fun a c => by simp [Gam0]; exact continuousOn_const)
    (fun μ _ => by simp [GamCLM0])
    (fun _ => 0) ⊤ True

theorem M0_t (μ : ℝ) : M0.t μ = 0 := by
  simp [M0, slotModelOfSegment, Geom.toModel, GamCLM0, trE]

theorem M0_Θ : M0.Θ = 0 := by
  simp [SlotModel.Θ, M0_t]

/-- **Non-vacuity and necessity of the gap hypothesis.** For the trivial segment all structural
hypotheses of the bridge hold (derivative formula, positivity, continuity, commutation), the slot
model has `t = 0`, and for every `ϖ > 0` it is not decodable: the hypothesis `ϖ ≤ |ln F₀(h) - ln F₀(0)|`
fails here and cannot be dropped. -/
theorem trivial_segment_not_decodable {ϖ : ℝ} (hϖ : 0 < ϖ) : ¬ M0.Decodable ϖ := by
  intro h
  have h1 := h.1
  rw [M0_Θ] at h1
  have hh := SlotModel.hh_pos (N := 2) (le_refl 2)
  have : 0 < theta0 2 ϖ := by unfold theta0; positivity
  linarith

end U11Y
