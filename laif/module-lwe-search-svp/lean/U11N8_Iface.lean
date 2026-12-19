import Mathlib
import U11M2_Main
import U11M3_World
import U11Q_Main
import MlweC

/-!
# Interface of the decoder branch of one round

Statements of results proved elsewhere that enter as hypotheses, as `Prop`-valued definitions.
-/

open MeasureTheory

namespace U11N8

/-- The Euclidean space of dimension `n`. -/
abbrev En (n : ℕ) := U11M3.En n

/-- Discretization condition at width `r`: `R ≥ 4 √n r ‖b*_j‖` for every vector of the
Gram-Schmidt orthogonalization of the basis of `X`. -/
def Discr {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R r : ℝ) : Prop :=
  ∀ j : Fin X.r, 4 * Real.sqrt P.n * r * ‖InnerProductSpace.gramSchmidt ℝ X.b j‖ ≤ R

/-- Statistical distance does not increase under a measurable map (statement used as hypothesis). -/
def I_sd_map : Prop := ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (f : α → β),
  Measurable f → ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    U11M3.sdM (μ.map f) (ν.map f) ≤ U11M3.sdM μ ν

/-- The output law of `N` runs of the sampling algorithm with widths `r`, as a plain function
`qs` of the decoder, the width `s` of the error, `N` and the widths. For `s > 0`, a decoder of
success probability `S > 0` and widths `r j ≥ 1/s` satisfying the discretization condition, it is
a probability measure within statistical distance `3 f √N + N 2^{-n}` of independent discrete
Gaussians of widths `r j` on `X`, where `f` is the failure probability of the decoder. -/
def I_Thm196b {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (R : ℝ)
    {m : ℕ} {Gd : AddSubgroup (U11M2.Eu m)} (G : AddSubgroup (U11M2.Eu m))
    (qs : ∀ (_ : U11M2.Decoder Gd) (_ : ℝ) (N : ℕ), (Fin N → ℝ) → Measure (Fin N → En P.n)) :
    Prop :=
  ∀ D s N r, 0 < s → 0 < D.S G s → (∀ j, 1 / s ≤ r j) → (∀ j, Discr X R (r j)) →
    IsProbabilityMeasure (qs D s N r) ∧
      U11M3.sdM (qs D s N r) (Measure.pi fun j => U11M3.dgM X.L (r j) 0) ≤
        3 * D.f G s * Real.sqrt N + N * 2 ^ (-(P.n : ℝ))

/-- The failure probability of the decoder `D a` is at most the failure probability of the
finite model at `a`. -/
def I_FailLe {S : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (M : U11Q.DecoderModel S F) {m : ℕ} {Gd : AddSubgroup (U11M2.Eu m)}
    (D : M.W → U11M2.Decoder Gd) (G : AddSubgroup (U11M2.Eu m)) (s d0 : ℝ) (I : ℕ) : Prop :=
  ∀ a, (D a).f G s ≤ M.fail d0 I a

/-- Every slot segment with `|||ū||| ≤ 1` is decodable (the hypothesis of the smooth test). -/
def I_Lemma213e {S : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (θ0 : ℝ) (Θs : ℕ → Fin S → (Fin S → F) → ℝ) (As : ℕ → Fin S → (Fin S → F) → F) : Prop :=
  U11Q.Lemma213e θ0 Θs As

end U11N8
