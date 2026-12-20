import U02M1_Main
import U02M2_Main

/-!
# Alternation bound with parameters chosen from the instance size

The tail parameters `mT, mC` and the tail probability `δ` are fixed as functions of `N`
(`mT, mC = O(log N)`), before the answer laws. The three tail conditions of the alternation
bound for the listing program and a stage-counter trace are then no longer assumptions.
-/

namespace U02W1

open QueryModel QueryModel.Prog CollList CollListMain CollListG U02C10
open MeasureTheory
open scoped ENNReal

/-- **Alternation bound with chosen parameters.** For every price vector `P` there is `a` such that,
for every `f : Fin N → Fin M` with `N ≥ 12`, there are `mT, mC ≤ a * ⌈log₂ N⌉` and `δ`, fixed before
the answer laws, such that for every level law with `H_Level` at error `τ ≤ 1 / 20`, every Grover
law with `H_BBHT`, every cost-dominating `A` and every stage-counter trace satisfying `H_AlgB`,
the alternation of the listing program and the trace is at most `48` times the minimum of the
two cost bounds. -/
theorem alternate_min_params (P : Prm) : ∃ a : ℕ, ∀ (N M C d : ℕ) [NeZero M] (f : Fin N → Fin M),
    12 ≤ N → ∃ (mT mC : ℕ) (δ : ℝ≥0∞), mT ≤ a * Nat.clog 2 N ∧ mC ≤ a * Nat.clog 2 N ∧
    ∀ {a' : U02CM.Prices} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
      [MeasurableSingletonClass Ω] [MeasurableSingletonClass Ξ] [Finite Ω] [Finite Ξ]
      (μ : MeasureTheory.Measure Ω) (ν : MeasureTheory.Measure Ξ)
      [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
      {aL : LQ (Fin N) → PMF (Option (Finset (Fin N)))}
      {aG : Finset (Fin N) → Finset (Fin M) → PMF (Finset (Fin M × Finset (Fin N)))}
      {R B₀ : ℕ} {τ : ℝ} (A : Ω → ℝ) (Y : Ξ → U02CM.Path f true) (p : Bool),
      H_Level f aL τ levelNone → τ ≤ 1 / 20 → H_Radix P R → H_BBHT f aG P B₀ δ →
      (∀ ω, 1 ≤ A ω) →
      ENNReal.ofReal (∫ ω, A ω ∂μ) ≤
        expCost (ansG f aL aG (rN N) mT mC) (gcost f P mT mC (rN N))
          (listProg f (Finset.univ : Finset (Fin N))) →
      H_AlgB (C := C) (d := d) (a := a') ν Y p →
      U02CM.alternate μ ν A (fun ξ => U02CM.time a' p (Y ξ)) ≤
      48 * min
        (runConst R mT ((1088 + 136 * (mC : ℝ)) * (P.κ : ℝ)) *
            ((N : ℝ) ^ ((2 : ℝ) / 3) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
              Real.sqrt (N : ℝ) * ((Kc f (Finset.univ : Finset (Fin N)) : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
          3 * (B₀ : ℝ) * Real.sqrt (N : ℝ) *
            ∑ u ∈ classes (Finset.univ : Finset (Fin N)) f,
              Real.sqrt ((cls (Finset.univ : Finset (Fin N)) f u).card : ℝ))
        (U02CM.overhead N M C d * U02T1.BB N (U02CM.count f) (U02CM.roots f p)) := by
  obtain ⟨a, ha⟩ := U02M2.params_exist P
  refine ⟨a, fun N M C d _ f hN => ?_⟩
  obtain ⟨mT, mC, δ, h1, h2, -, hT, hC, hδ⟩ := ha N hN
  refine ⟨mT, mC, δ, h1, h2, fun {a'} {Ω Ξ} _ _ _ _ _ _ μ ν _ _ {aL} {aG} {R B₀} {τ} A Y p
    hH hτ hRad hG hA1 hA hB => ?_⟩
  exact U02M1.alternate_min_final' f μ ν A Y p hN hH hτ hRad hG hT hC hδ hA1 hA hB


/-- Instance at `N = 512`, `P = ⟨1, 1, 1, 1⟩`, the function `fOne512` with the exact level law
`aL_fOne512` and Grover law `aG_fOne512`, `R = B₀ = 1`, `τ = 1 / 20`, on one-point probability
spaces. Every hypothesis up to the cost domination `hA` and the trace hypothesis `H_AlgB` is
discharged; these two remain as premises of the implication. -/
theorem alternate_min_params_nonvac_512 (C d : ℕ) :
    ∃ (mT mC : ℕ) (δ : ℝ≥0∞), H_BBHT fOne512 aG_fOne512 U02M2.P0 1 δ ∧
      ∀ {a' : U02CM.Prices} (A : Unit → ℝ) (Y : Unit → U02CM.Path fOne512 true) (p : Bool),
      (∀ ω, 1 ≤ A ω) →
      ENNReal.ofReal (∫ ω, A ω ∂(Measure.dirac ())) ≤
        expCost (ansG fOne512 aL_fOne512 aG_fOne512 (rN 512) mT mC)
          (gcost fOne512 U02M2.P0 mT mC (rN 512))
          (listProg fOne512 (Finset.univ : Finset (Fin 512))) →
      H_AlgB (C := C) (d := d) (a := a') (Measure.dirac ()) Y p →
      U02CM.alternate (Measure.dirac ()) (Measure.dirac ()) A
          (fun ξ => U02CM.time a' p (Y ξ)) ≤
        48 * min
          (runConst 1 mT ((1088 + 136 * (mC : ℝ)) * (U02M2.P0.κ : ℝ)) *
              (((512 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) *
                  ((Kc fOne512 (Finset.univ : Finset (Fin 512)) : ℝ) + 1) ^ ((1 : ℝ) / 3) +
                Real.sqrt ((512 : ℕ) : ℝ) *
                  ((Kc fOne512 (Finset.univ : Finset (Fin 512)) : ℝ) + 1) ^ ((3 : ℝ) / 4)) +
            3 * ((1 : ℕ) : ℝ) * Real.sqrt ((512 : ℕ) : ℝ) *
              ∑ u ∈ classes (Finset.univ : Finset (Fin 512)) fOne512,
                Real.sqrt ((cls (Finset.univ : Finset (Fin 512)) fOne512 u).card : ℝ))
          (U02CM.overhead 512 512 C d * U02T1.BB 512 (U02CM.count fOne512)
            (U02CM.roots fOne512 p)) := by
  obtain ⟨a, ha⟩ := alternate_min_params U02M2.P0
  obtain ⟨mT, mC, δ, -, -, hall⟩ := ha 512 512 C d fOne512 (by norm_num)
  have hG : H_BBHT fOne512 aG_fOne512 U02M2.P0 1 δ := ⟨groverSpec_aG_fOne512 δ, le_rfl⟩
  refine ⟨mT, mC, δ, hG, fun {a'} A Y p hA1 hA hB => ?_⟩
  exact hall (a' := a') (Measure.dirac ()) (Measure.dirac ()) (aL := aL_fOne512)
    (aG := aG_fOne512) (R := 1) (B₀ := 1) (τ := 1 / 20) A Y p
    (U02C11.hLevel_aL_fOne512 (by norm_num)) le_rfl ⟨le_rfl, le_rfl⟩ hG hA1 hA hB

/-- Failing case: with `mT = mC = 0` no `δ` satisfies the side conditions. -/
theorem alternate_params_fails_zero (P : Prm) {N : ℕ} (hN : 12 ≤ N) {δ : ℝ≥0∞}
    (hT : ENNReal.ofReal (Real.exp (-((0 : ℕ) : ℝ) / 24000)) ≤ δ) :
    ¬ (((badCoeff P N 0 0 (glueWF P 0 N) : ℕ) : ℝ≥0∞) * δ ≤ 1) :=
  U02M2.hδ_fails_zero P hN hT

end U02W1
