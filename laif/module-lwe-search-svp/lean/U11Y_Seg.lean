import U11Y_Geom

/-!
# The second-moment difference of a segment of experiment models, as a slot model

For a family `seg μ` of parameter triples with models `D_μ` on `E = V ⊕ R^N`, the second-moment
difference `Γ_μ` is the continuous linear map of `E` underlying `(seg μ).D.Γ`. It is self-adjoint,
and the norm bound of Proposition 20.9(b) for the slot model with these maps follows from
`U11H2.prop209b_slot`.
-/

noncomputable section

open Real MeasureTheory Set

namespace U11Y
open U11G

variable {n N : ℕ}

instance finES : FiniteDimensional ℝ (ES n N) :=
  WithLp.instModuleFinite 2 ℝ (VS n × RN N)

/-- A linear map of a finite-dimensional normed space as a continuous linear map. -/
def toCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] E) : E →L[ℝ] E := LinearMap.toContinuousLinearMap f

/-- The second-moment difference of the model at `μ`, as a continuous linear map of `E`. -/
def segΓ (seg : ℝ → U11H2.Triple (VS n) (ES n N)) (μ : ℝ) : ES n N →L[ℝ] ES n N :=
  toCLM (seg μ).D.Γ

theorem segΓ_apply (seg : ℝ → U11H2.Triple (VS n) (ES n N)) (μ : ℝ) (w : ES n N) :
    segΓ seg μ w = (seg μ).D.Γ w := rfl

/-- The second-moment difference is self-adjoint. -/
theorem segΓ_sa (seg : ℝ → U11H2.Triple (VS n) (ES n N)) (μ : ℝ) : IsSelfAdjoint (segΓ seg μ) := by
  refine (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 (fun x y => ?_)
  simp only [ContinuousLinearMap.coe_coe, segΓ_apply]
  rw [real_inner_comm, (seg μ).D.hΓ x y, (seg μ).D.hΓ y x]
  simp only [mul_comm (inner ℝ _ x) (inner ℝ _ y)]

/-- **Proposition 20.9(b) for the slot model of a segment.** -/
theorem prop209b_of_seg (hLI : U11H2.LinearImages (VS n) (ES n N)) (hC : U11H2.Cor54a (ES n N))
    (hL : U11H2.Lemma205 (ES n N)) (seg : ℝ → U11H2.Triple (VS n) (ES n N))
    (M : SlotModel n N) {ε σ₀ : ℝ} {nr m' : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε' : U11H2.epsP ε nr ≤ 1 / 2) (hσ₀ : 0 < σ₀)
    (hm : ∀ μ, 0 ≤ μ → μ ≤ hh N → (seg μ).D.m = m')
    (hwidth : ∀ μ, 0 ≤ μ → μ ≤ hh N → (seg μ).σ = σ₀)
    (hcbar : ∀ μ, 0 ≤ μ → μ ≤ hh N → (seg μ).cbar ≤ Real.sqrt 2)
    (X' : Submodule ℤ (VS n)) (hX'X : ∀ μ, 0 ≤ μ → μ ≤ hh N → X' ≤ (seg μ).X)
    (hrk : U11H2.rk X' ≤ nr) (hsm : U11H2.SmoothAt ε (σ₀ / 2) X')
    (hΓ : ∀ μ ∈ Icc 0 (hh N), M.Γ μ = segΓ seg μ)
    (hJ : ∀ μ ∈ Icc 0 (hh N), M.J μ = (seg μ).J)
    (hspan : M.spanX = Submodule.span ℝ (X' : Set (VS n))) :
    M.Prop209b (m' : ℝ) (U11H2.epsP ε nr) := by
  intro μ hμ w hw
  have h := U11H2.prop209b_slot hLI hC hL seg hε0 hε1 hε' hσ₀ hm hwidth hcbar X' hX'X hrk hsm
    μ hμ.1 hμ.2 w (hspan ▸ hw)
  rw [hΓ μ hμ, hJ μ hμ]
  exact h

end U11Y
