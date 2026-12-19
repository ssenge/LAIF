import Mathlib
import U11M3_Dg
import U11M3_SD
import U11M2_Main
import U11Q_Main

/-!
# Interface of the finite round model

Named hypotheses used by the finite model of one round: nearest plane rounding, the statistical
distance toolkit, and the comparison of the failure probabilities.
-/

open MeasureTheory

namespace U11N7

/-- The Euclidean space `ℝ^n`. -/
abbrev En (n : ℕ) := U11M3.En n

/-- Nearest plane rounding for the basis `b`: `np` takes values in the lattice, commutes with
translation by lattice vectors, and returns the lattice point `x` for every target `t` with
`‖t - x‖ < (1/2) ‖b~_i‖` for all `i` (the Gram-Schmidt vectors `b~_i`). -/
def I_NP {n d : ℕ} (b : Fin d → En n) (np : En n → En n) : Prop :=
  (∀ t, np t ∈ MlweJ.lat b) ∧ (∀ t x, x ∈ MlweJ.lat b → np (t + x) = np t + x) ∧
  (∀ x ∈ MlweJ.lat b, ∀ t,
    (∀ i, ‖t - x‖ < (1 / 2) * ‖InnerProductSpace.gramSchmidt ℝ b i‖) → np t = x)

/-- Statistical distance does not increase under a measurable map. -/
def I_sd_map : Prop := ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (f : α → β),
  Measurable f → ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    U11M3.sdM (μ.map f) (ν.map f) ≤ U11M3.sdM μ ν

/-- Statistical distance of finite products is at most the sum of the distances. -/
def I_sd_pi : Prop := ∀ {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, MeasurableSpace (α i)]
  (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
  U11M3.sdM (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, U11M3.sdM (μ i) (ν i)

/-- Statistical distance does not increase under a common kernel. -/
def I_sd_bind : Prop := ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  (κ : α → Measure β), Measurable κ → (∀ a, IsProbabilityMeasure (κ a)) →
  ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
  U11M3.sdM (μ.bind κ) (ν.bind κ) ≤ U11M3.sdM μ ν

/-- The failure probability of a decoder in a finite model dominates that of the real decoder. -/
def I_FailLe {S m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    {Λ : AddSubgroup (U11M2.Eu m)} (M : U11Q.DecoderModel S F) (D : M.W → U11M2.Decoder Λ)
    (G : AddSubgroup (U11M2.Eu m)) (s d0 : ℝ) (I : ℕ) : Prop :=
  ∀ a, (D a).f G s ≤ M.fail d0 I a

end U11N7
