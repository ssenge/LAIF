import Mathlib
import U11Q_Main

/-!
# Interface statements of the decoder test

The two statements below are the hypotheses of the smooth version of the decoder test, as
predicates on the finite decoder model.  They are adapted to the real types: the model is a
`U11Q.DecoderModel S F`, and the invariants are the families `Θs`, `As` of segment invariants.
-/

noncomputable section

namespace U11N2

/-- Concentration of the error vector in the slot norm: the error exceeds `d₀` in the maximum slot
norm with probability at most `q₀`. -/
def I_Fact23b {S : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (M : U11Q.DecoderModel S F) (d0 q0 : ℝ) : Prop := M.Fact23b d0 q0

/-- Every slot segment with maximum slot norm at most `1` is decodable. -/
def I_Lemma213e {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (θ0 : ℝ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ) (As : ℕ → Fin S → (Fin S → F) → F) : Prop :=
  U11Q.Lemma213e θ0 Θs As

end U11N2
