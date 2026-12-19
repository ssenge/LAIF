import Mathlib
import U11Q_Main

/-!
# Interface definitions for the median-of-means decoder step

This module exposes `I_MoMFail`, the stagewise median-of-means failure-bound interface predicate
for a finite decoder model `U11Q.DecoderModel S F`.
-/

namespace U11N3

/-- Stagewise median-of-means failure bound for a finite decoder model: for every error `e` with
slot norm at most `d0`, every stage `i < I`, and every state `x` with `|||e - x||| <= d_i`, the
probability that stage `i` starts at `x` and has a slot estimate farther than `θ0 / 400` from the
segment invariants `(Θs, As)` is at most `p` times the probability that stage `i` starts at `x`.

Type adaptation from the untyped interface specification: explicit binders
`{S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]`,
`(M : U11Q.DecoderModel S F)`, `(θ0 d0 p : ℝ)`,
`(Θs : ℕ → Fin S → (Fin S → F) → ℝ)`, `(As : ℕ → Fin S → (Fin S → F) → F)`, and `(I : ℕ)` are
supplied to match `U11Q.DecoderModel.MoMFailAll`. -/
def I_MoMFail {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (M : U11Q.DecoderModel S F) (θ0 d0 p : ℝ)
    (Θs : ℕ → Fin S → (Fin S → F) → ℝ) (As : ℕ → Fin S → (Fin S → F) → F) (I : ℕ) : Prop :=
  M.MoMFailAll θ0 d0 p Θs As I

end U11N3
