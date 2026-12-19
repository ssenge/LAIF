import Mathlib
import U11M3_SD

/-!
# Statistical distance toolkit interface

Propositional statements for the four basic properties of the statistical distance `U11M3.sdM`
on probability measures: data processing under measurable maps, subadditivity on finite
products, distance to a conditioned measure, and data processing under Markov kernels.
-/

open MeasureTheory

namespace U11N5

/-- Data-processing inequality for measurable pushforwards of probability measures. -/
def I_sd_map : Prop := ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (f : α → β), Measurable f →
  ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], U11M3.sdM (μ.map f) (ν.map f) ≤ U11M3.sdM μ ν

/-- Subadditivity of statistical distance on finite product probability measures. -/
def I_sd_pi : Prop := ∀ {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, MeasurableSpace (α i)]
  (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
  U11M3.sdM (Measure.pi μ) (Measure.pi ν) ≤ ∑ i, U11M3.sdM (μ i) (ν i)

/-- Statistical distance between a probability measure and its conditioning on a positive-measure
measurable set is at most the measure of the complement. -/
def I_sd_cond : Prop := ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α),
  MeasurableSet A → 0 < μ A → U11M3.sdM μ ((μ A)⁻¹ • μ.restrict A) ≤ (μ Aᶜ).toReal

/-- Data-processing inequality for composition with a measurable Markov kernel. -/
def I_sd_bind : Prop := ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (κ : α → Measure β), Measurable κ →
  (∀ a, IsProbabilityMeasure (κ a)) → ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
  U11M3.sdM (μ.bind κ) (ν.bind κ) ≤ U11M3.sdM μ ν

end U11N5
