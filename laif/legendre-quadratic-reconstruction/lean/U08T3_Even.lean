import Mathlib
import LegMain
import LegCirc3

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-!
# Theorem 3 for even `n`: the circuit-level statement

The four stages of one run (uniform state, oracle query with flag, Fourier transform over `Fⁿ`, direction gate,
Fourier transform over the line parameter) are norm preserving, the measured pair `(k₀, w)` has exactly the
distribution `LegModel.runProb`, a kept sample satisfies the sampled equation except with probability `2/q`,
the sampled equation is a linear equation in the unknowns `(s', M')`, and with enough independent runs of the
circuit the linear system has the unique solution `(s, ssᵀ - D A⁻¹)` and the output equals `f` up to a square
factor, except with probability `δ + 2M/q`.
-/

open Finset Matrix

noncomputable section

namespace U08T3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

open LegCirc (nrm)
open LegCirc3 LegModel

section Even

variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F)

/-- The distribution of the measured outcome of the circuit, as a function on outcomes. -/
def circDist : Option ((Fin n → F) × F) → ℝ := measDist (state4 χ ψ A s D)

theorem state2_nrm (hψ : ψ.IsPrimitive) : nrm (state2 χ ψ A s D) = 1 := by
  unfold state2 state1
  rw [fourierGateN_nrm ψ hψ, oracleFlagGateG_nrm, nrm_unifN]

theorem state3_nrm (hψ : ψ.IsPrimitive) : nrm (state3 χ ψ A s D) = 1 := by
  unfold state3
  rw [dirGate_nrm, state2_nrm χ ψ A s D hψ]

/-- **Register-level correctness of the stages.** Every stage state has norm one, the measurement outcomes
form a probability distribution, and this distribution is the model distribution `runProb`. -/
theorem stages (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) (hn : Even n)
    (hA : A.IsSymm) (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) :
    nrm (unifN F n) = 1 ∧ nrm (state1 χ A s D) = 1 ∧ nrm (state2 χ ψ A s D) = 1 ∧
    nrm (state3 χ ψ A s D) = 1 ∧ nrm (state4 χ ψ A s D) = 1 ∧
    ∑ o, circDist χ ψ A s D o = 1 ∧ ∀ o, circDist χ ψ A s D o = runProb ψ A s D o := by
  refine ⟨nrm_unifN n, ?_, state2_nrm χ ψ A s D hψ, state3_nrm χ ψ A s D hψ, state4_nrm χ ψ A s D hψ,
    measDist_sum χ ψ A s D hψ, fun o => circuit_runProb χ hχ hq ψ hψ h2 hn A hA hdet hD s o⟩
  unfold state1
  rw [oracleFlagGateG_nrm, nrm_unifN]

/-- The circuit distribution is nonnegative. -/
theorem circDist_nonneg (o : Option ((Fin n → F) × F)) : 0 ≤ circDist χ ψ A s D o :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- **A kept sample of the circuit violates the sampled equation with probability at most `2/q`.** The sampled
equation is `(w + k₀·s)² = D Q*(k₀)`, equivalently `w² + 2w(k₀·s) + k₀ᵀ M k₀ = 0` with `M = ssᵀ - D A⁻¹`. -/
theorem circuit_sample_equation (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0)
    (hn : Even n) (hA : A.IsSymm) (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) :
    ∑ o, (if CorrO A s D o then 0 else circDist χ ψ A s D o) ≤ 2 / Fintype.card F := by
  have h := wrong_prob_le ψ A s D hψ h2 hD
  rw [Fintype.sum_option]
  simp only [CorrO, ite_true, zero_add]
  simpa [circDist, circuit_runProb χ hχ hq ψ hψ h2 hn A hA hdet hD s, runProb] using h

/-- **Link of a sample to the linear system.** A correct sample `(k₀, w)` is a linear equation
`2w (k₀·s') + k₀ᵀ M' k₀ = -w²` in the unknowns `(s', M')` that the true pair `(s, ssᵀ - D A⁻¹)` satisfies, the
true pair has symmetric second component, and the symmetric unknowns form a space of dimension at most
`n + n(n+1)/2`. -/
theorem sample_to_system (hA : A.IsSymm) (p : (Fin n → F) × F) (hp : Corr A s D p) :
    ell p (uTrue A s D) = -p.2 ^ 2 ∧ (uTrue A s D).2.IsSymm ∧
      Module.finrank F (Usym n F) ≤ numUnknowns n :=
  ⟨(corr_iff_ell A s D p).1 hp, (mem_Usym).1 (uTrue_mem A s D hA), finrank_Usym_le n⟩

/-- If all samples are correct and the homogeneous system has only the zero solution, the solve returns the
true pair, and then the output satisfies `χ(f̂) = χ(f)` on all of `Fⁿ` for the admissible scalars. -/
theorem system_to_output (hq : χ.IsQuadratic) (hA : A.IsSymm) (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0)
    {l : List (Outcome n F)} (hcorr : ∀ o ∈ l, CorrO A s D o) (hV : Vsol l = ⊥) :
    Good A s D χ l :=
  good_of A s D χ hq hA hdet hD hcorr hV

/-- **Theorem 3, `n` even, for the circuit.** With `M ≥ 8 d + 16 ln(1/δ)` independent runs of the circuit,
`d = n + n(n+1)/2`, and `q ≥ 62`, the probability that the solve does not return `(s, ssᵀ - D A⁻¹)` or the
output is not equal to `f` up to a square factor is at most `δ + 2M/q`. -/
theorem even_failure_circuit (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0)
    (hn : Even n) (hn2 : 2 ≤ n) (hA : A.IsSymm) (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0)
    (hq62 : (62 : ℝ) ≤ Fintype.card F) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ)
    (hM : 8 * (numUnknowns n : ℝ) + 16 * Real.log (1 / δ) ≤ M) :
    runsExp (circDist χ ψ A s D) M (fun l => if Good A s D χ l then 0 else 1) ≤
      δ + 2 * M / Fintype.card F := by
  have e : circDist χ ψ A s D = runProb ψ A s D :=
    funext fun o => circuit_runProb χ hχ hq ψ hψ h2 hn A hA hdet hD s o
  rw [e]
  exact even_failure χ hχ hq ψ hψ h2 hn hn2 A hA hdet hD s hq62 δ hδ hδ1 M hM

end Even

end U08T3
