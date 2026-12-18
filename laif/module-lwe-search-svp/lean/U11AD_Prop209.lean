import Mathlib
import U11H2_Main
import U11G_Model

/-!
# The two forms of the bound on `Γ`

`U11H2.Prop209bSlot seg h m' ε' X'` bounds `‖Γ_μ J_μ w‖` for the segment of triples; the slot model
field `U11G.SlotModel.Prop209b m' ε'` asks for `‖Γ_μ J_μ w‖ ≤ 21 m' ε' √2 ‖w‖` for `μ` in `[0, h]`,
`w` in the span of the lattice.  The two agree once the data of the segment are those of the model.
-/

open Set

namespace U11AD

open U11H2 U11G

variable {n N : ℕ}

/-- Data of the slot model agree with the data of the segment of triples on `[0, h]`. -/
structure SegMatch (M : SlotModel n N) (seg : ℝ → Triple (VS n) (ES n N)) (X' : Submodule ℤ (VS n)) :
    Prop where
  Γ_eq : ∀ μ ∈ Icc 0 (hh N), ∀ x, M.Γ μ x = (seg μ).D.Γ x
  J_eq : ∀ μ ∈ Icc 0 (hh N), M.J μ = (seg μ).J
  span_eq : M.spanX = Submodule.span ℝ (X' : Set (VS n))

/-- `[D5/B5]` The segment form implies the slot form. -/
theorem prop209b_of_slot (M : SlotModel n N) (seg : ℝ → Triple (VS n) (ES n N))
    (X' : Submodule ℤ (VS n)) (hM : SegMatch M seg X') {m' : ℕ} {ε' : ℝ}
    (hP : Prop209bSlot seg (hh N) m' ε' X') : M.Prop209b (m' : ℝ) ε' := by
  intro μ hμ w hw
  rw [hM.Γ_eq μ hμ, hM.J_eq μ hμ]
  exact hP μ hμ.1 hμ.2 w (hM.span_eq ▸ hw)

/-- The slot form implies the segment form on `[0, h]`. -/
theorem slot_to_prop209bSlot (M : SlotModel n N) (seg : ℝ → Triple (VS n) (ES n N))
    (X' : Submodule ℤ (VS n)) (hM : SegMatch M seg X') {m' : ℕ} {ε' : ℝ}
    (hP : M.Prop209b (m' : ℝ) ε') : Prop209bSlot seg (hh N) m' ε' X' := by
  intro μ hμ0 hμh w hw
  have := hP μ ⟨hμ0, hμh⟩ w (hM.span_eq ▸ hw)
  rwa [hM.Γ_eq μ ⟨hμ0, hμh⟩, hM.J_eq μ ⟨hμ0, hμh⟩] at this

/-- `[B5]` From the hypotheses of the segment bound to the slot form, with `ε' = (1+ε)^n - 1`. -/
theorem prop209b_of_h2 (hLI : LinearImages (VS n) (ES n N)) (hC : Cor54a (ES n N))
    (hL : Lemma205 (ES n N))
    (M : SlotModel n N) (seg : ℝ → Triple (VS n) (ES n N))
    {ε σ₀ : ℝ} {m' : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε' : epsP ε n ≤ 1 / 2) (hσ₀ : 0 < σ₀)
    (hm : ∀ μ, 0 ≤ μ → μ ≤ hh N → (seg μ).D.m = m')
    (hwidth : ∀ μ, 0 ≤ μ → μ ≤ hh N → (seg μ).σ = σ₀)
    (hcbar : ∀ μ, 0 ≤ μ → μ ≤ hh N → (seg μ).cbar ≤ Real.sqrt 2)
    (X' : Submodule ℤ (VS n)) (hX'X : ∀ μ, 0 ≤ μ → μ ≤ hh N → X' ≤ (seg μ).X)
    (hrk : rk X' ≤ n) (hsm : SmoothAt ε (σ₀ / 2) X') (hM : SegMatch M seg X') :
    M.Prop209b (m' : ℝ) (epsP ε n) :=
  prop209b_of_slot M seg X' hM
    (prop209b_slot hLI hC hL seg hε0 hε1 hε' hσ₀ hm hwidth hcbar X' hX'X hrk hsm)

end U11AD
