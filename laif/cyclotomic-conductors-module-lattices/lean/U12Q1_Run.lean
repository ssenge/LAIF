import Mathlib
import U12Q1_Real
/-! The determinant bookkeeping of a run: dilations multiply the determinant by at least `1.97`,
cuts divide it by a factor bounded by a power of a base. -/

namespace U12Q1
open Real

/-- An event of a run on the determinant of the current lattice: a dilation multiplying it by `f`,
or a cut dividing it by `g` and lowering the rank by `k`. -/
inductive Ev
  | dil (f : ℝ)
  | cut (g : ℝ) (k : ℕ)

/-- The determinant after the events, starting from `D`. -/
noncomputable def detAfter : ℝ → List Ev → ℝ
  | D, [] => D
  | D, Ev.dil f :: t => detAfter (D * f) t
  | D, Ev.cut g _ :: t => detAfter (D / g) t

/-- Number of dilations. -/
def nDil : List Ev → ℕ
  | [] => 0
  | Ev.dil _ :: t => nDil t + 1
  | Ev.cut _ _ :: t => nDil t

/-- Total rank removed by the cuts. -/
def nCut : List Ev → ℕ
  | [] => 0
  | Ev.dil _ :: t => nCut t
  | Ev.cut _ k :: t => nCut t + k

/-- Sum of the logarithms of the cut factors. -/
noncomputable def logCuts : List Ev → ℝ
  | [] => 0
  | Ev.dil _ :: t => logCuts t
  | Ev.cut g _ :: t => logCuts t + Real.log g

/-- Every dilation factor is at least `1.97`, and every cut factor `g` is positive with
`g ≤ B ^ k` for the rank `k` it removes. -/
def Good (B : ℝ) : List Ev → Prop
  | [] => True
  | Ev.dil f :: t => 1.97 ≤ f ∧ Good B t
  | Ev.cut g k :: t => 0 < g ∧ g ≤ B ^ k ∧ Good B t

lemma detAfter_pos (B : ℝ) : ∀ (evs : List Ev) (D : ℝ), 0 < D → Good B evs → 0 < detAfter D evs
  | [], D, hD, _ => hD
  | Ev.dil f :: t, D, hD, ⟨hf, ht⟩ => detAfter_pos B t (D * f) (mul_pos hD (by linarith)) ht
  | Ev.cut g k :: t, D, hD, ⟨hg, _, ht⟩ => detAfter_pos B t (D / g) (div_pos hD hg) ht

/-- Determinant bookkeeping: `J log 1.97 ≤ log det M - log det L₁ + Σ log g_i`. -/
theorem log_det_run (B : ℝ) : ∀ (evs : List Ev) (D : ℝ), 0 < D → Good B evs →
    (nDil evs : ℝ) * Real.log 1.97 ≤ Real.log (detAfter D evs) - Real.log D + logCuts evs
  | [], D, hD, _ => by simp [nDil, detAfter, logCuts]
  | Ev.dil f :: t, D, hD, ⟨hf, ht⟩ => by
    have ih := log_det_run B t (D * f) (mul_pos hD (by linarith)) ht
    have hlf : Real.log 1.97 ≤ Real.log f := Real.log_le_log (by norm_num) hf
    rw [Real.log_mul hD.ne' (by linarith)] at ih
    simp only [nDil, detAfter, logCuts, Nat.cast_add, Nat.cast_one]
    linarith
  | Ev.cut g k :: t, D, hD, ⟨hg, hgk, ht⟩ => by
    have ih := log_det_run B t (D / g) (div_pos hD hg) ht
    rw [Real.log_div hD.ne' hg.ne'] at ih
    simp only [nDil, detAfter, logCuts]
    linarith

/-- The cut factors: `Σ log g_i ≤ l log B` where `l` is the total rank removed, for `B > 0`. -/
theorem logCuts_le (B : ℝ) (hB : 0 < B) : ∀ (evs : List Ev), Good B evs →
    logCuts evs ≤ (nCut evs : ℝ) * Real.log B
  | [], _ => by simp [logCuts, nCut]
  | Ev.dil f :: t, ⟨hf, ht⟩ => by simpa [logCuts, nCut] using logCuts_le B hB t ht
  | Ev.cut g k :: t, ⟨hg, hgk, ht⟩ => by
    have ih := logCuts_le B hB t ht
    have : Real.log g ≤ k * Real.log B := by
      calc Real.log g ≤ Real.log (B ^ k) := Real.log_le_log hg hgk
        _ = k * Real.log B := by simp [Real.log_pow]
    simp only [logCuts, nCut, Nat.cast_add]
    linarith

end U12Q1
