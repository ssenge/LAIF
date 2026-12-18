import Mathlib
import U11D_Main
import U11Q_Det
import U11G_Model
import U11F_Model

/-!
# The decodability predicate in its three forms

The condition `Θ ≥ 0.4 θ₀ ∧ ‖(2/Θ) A - u‖ ≤ 1/8` occurs for a single slot (`U11D.Dec`), for the
family of segment invariants indexed by stage and slot (`U11Q.Dec`), and for a slot segment of the
slot model (`U11G.SlotModel.Decodable`, with the slot norm).  All three carry the same constants.
-/

namespace U11AD

/-- The family form restricted to one segment is the single-slot form. -/
theorem dec_Q_iff_D {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (θ0 : ℝ)
    (Θs : ℕ → Fin S → (Fin S → F) → ℝ) (As : ℕ → Fin S → (Fin S → F) → F) (i : ℕ) (j : Fin S)
    (u : Fin S → F) :
    U11Q.Dec θ0 Θs As i j u ↔ U11D.Dec θ0 (Θs i j u) (As i j u) (u j) := Iff.rfl

/-- The constants of the single-slot form: threshold `0.4 θ₀` and radius `1/8`. -/
theorem dec_D_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ0 Θ : ℝ) (A u : E) :
    U11D.Dec θ0 Θ A u ↔ (0.4 * θ0 ≤ Θ ∧ ‖(2 / Θ) • A - u‖ ≤ 1 / 8) := Iff.rfl

/-- The map `x ↦ (N/2)^{1/2} P_i x`, whose norm is the slot norm. -/
noncomputable def slotEmb {n N : ℕ} (M : U11G.SlotModel n N) : U11G.VS n →L[ℝ] U11G.VS n :=
  Real.sqrt ((N : ℝ) / 2) • M.Pi

theorem norm_slotEmb {n N : ℕ} (M : U11G.SlotModel n N) (x : U11G.VS n) :
    ‖slotEmb M x‖ = M.slotNorm x := by
  unfold slotEmb U11G.SlotModel.slotNorm
  simp [norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The slot form: decodability of a slot segment is the single-slot form for the segment data
`(Θ, (N/2)^{1/2} P_i A)` and offset `(N/2)^{1/2} P_i P_i u₀` in the Euclidean norm. -/
theorem decodable_iff_dec {n N : ℕ} (M : U11G.SlotModel n N) (ϖ : ℝ) :
    M.Decodable ϖ ↔
      U11D.Dec (U11G.theta0 N ϖ) M.Θ (slotEmb M M.A) (slotEmb M (M.Pi M.u0)) := by
  unfold U11G.SlotModel.Decodable U11D.Dec
  rw [← norm_slotEmb, map_sub, map_smul]

/-- The threshold of the slot model is the threshold of the nearly orthogonal step at `h = hh N`. -/
theorem theta0_eq (N : ℕ) (ϖ : ℝ) : U11G.theta0 N ϖ = U11F.theta0 ϖ (U11G.hh N) := rfl

end U11AD
