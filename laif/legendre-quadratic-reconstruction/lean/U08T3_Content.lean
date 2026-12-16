import Mathlib
import LegMain
import U08T3_Even
import U08T3_Odd

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-!
# Non-vacuity of the circuit-level Theorem 3

Concrete instances in which all hypotheses of the circuit-level theorems hold, and cases where the conclusion
fails once a hypothesis is dropped (no runs; embedding of rank below `n - 1`).
-/

open Finset Matrix

noncomputable section

namespace U08T3

open LegModel LegCirc3 LegOdd

/-- The stages, the sample equation and the linear system for `F = ZMod 5`, `n = 2`, `A = 1`, `D = 1`, `s = 0`:
all stage states have norm one, the circuit distribution is the model distribution, and the isotropic
direction `(1, 2)` is measured with the outcome `w = 0`, a correct sample, with positive probability; this
sample is a linear equation satisfied by the true pair. -/
theorem stages_content :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    ∃ (χ : MulChar (ZMod 5) ℂ) (ψ : AddChar (ZMod 5) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧
      LegCirc.nrm (state4 χ ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (0 : Fin 2 → ZMod 5) 1) = 1 ∧
      (∀ o, circDist χ ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (0 : Fin 2 → ZMod 5) 1 o =
        runProb ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (0 : Fin 2 → ZMod 5) 1 o) ∧
      0 < circDist χ ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (0 : Fin 2 → ZMod 5) 1 (some (![1, 2], 0)) ∧
      Corr (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (0 : Fin 2 → ZMod 5) 1 (![1, 2], 0) ∧
      ell (n := 2) (F := ZMod 5) (![1, 2], 0) (uTrue (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1) = -(0 : ZMod 5) ^ 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨χ, ψ, hχ, hq, hψ, h2, hn, hA, hdet, hD, hnrm, hdist, hpos⟩ := LegCirc3.circuit_content
  have hiso : Corr (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (0 : Fin 2 → ZMod 5) 1 (![1, 2], 0) := by
    have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
    have hQ : LegB.Qstar (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (![1, 2] : Fin 2 → ZMod 5) = 0 := by
      simp only [LegB.Qstar, inv_one, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
      simp
      linear_combination h5
    rw [corr_iff]
    simp [hQ]
  exact ⟨χ, ψ, hχ, hq, hψ, hnrm, hdist, hpos, hiso,
    (sample_to_system (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1 hA _ hiso).1⟩

/-- **Non-vacuity, `n` even.** `F = ZMod 67`, `n = 2`, `A = 1`, `D = 1`, `s = 0`, `δ = 1/2`, `M = 60`. -/
theorem even_circuit_content :
    have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
    ∃ (χ : MulChar (ZMod 67) ℂ) (ψ : AddChar (ZMod 67) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧
      runsExp (circDist χ ψ (1 : Matrix (Fin 2) (Fin 2) (ZMod 67)) (0 : Fin 2 → ZMod 67) 1) 60
          (fun l => if Good (1 : Matrix (Fin 2) (Fin 2) (ZMod 67)) (0 : Fin 2 → ZMod 67) 1 χ l then 0 else 1) ≤
        1 / 2 + 2 * (60 : ℕ) / Fintype.card (ZMod 67) := by
  have hp : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have hring : ringChar (ZMod 67) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨hχ, hq, -⟩ := LegendreRecon.gauss_hypotheses hring
  have hψ : (ZMod.stdAddChar (N := 67) : AddChar (ZMod 67) ℂ).IsPrimitive := ZMod.isPrimitive_stdAddChar 67
  have h2 : (2 : ZMod 67) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 67).1 (by exact_mod_cast h); omega
  have hcard : (62 : ℝ) ≤ Fintype.card (ZMod 67) := by rw [ZMod.card]; norm_num
  have hlog : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 / 2))
    norm_num at this ⊢; linarith
  have hM : (8 * (numUnknowns 2 : ℝ) + 16 * Real.log (1 / (1 / 2 : ℝ)) ≤ (60 : ℕ)) := by
    norm_num [numUnknowns]; norm_num at hlog; linarith
  exact ⟨_, ZMod.stdAddChar (N := 67), hχ, hq, hψ,
    even_failure_circuit _ _ 1 0 hχ hq hψ h2 even_two le_rfl Matrix.isSymm_one (by simp) one_ne_zero hcard
      (1 / 2) (by norm_num) (by norm_num) 60 hM⟩

/-- Without runs the circuit-level conclusion fails: with `M = 0` the failure probability is `1`. -/
theorem even_circuit_fails_without_runs
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic)
    (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm) (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (s : Fin n → F) :
    runsExp (circDist χ ψ A s D) 0 (fun l => if Good A s D χ l then 0 else 1) = 1 := by
  have e : circDist χ ψ A s D = runProb ψ A s D :=
    funext fun o => circuit_runProb χ hχ hq ψ hψ h2 hn A hA hdet hD s o
  rw [e]
  exact LegMain.theorem3_even_fails_without_runs χ ψ hn1 A s D

/-- **Non-vacuity, `n` odd.** `F = ZMod 67`, `n = 3`, `A = 1`, `D = 1`, `s = 0`, normals the standard basis,
`β = 2`, `δ = 1/2`, `M = 300`. -/
theorem odd_circuit_content :
    have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
    ∃ (χ : MulChar (ZMod 67) ℂ) (ψ : AddChar (ZMod 67) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧
      LegOdd.Generic (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (0 : Fin 3 → ZMod 67) 1
        (fun i => Pi.single i 1) 2 ∧
      oddFailC χ ψ (1 : Matrix (Fin 3) (Fin 3) (ZMod 67)) (0 : Fin 3 → ZMod 67) 1
          (fun i => Pi.single i 1) 2 300 ≤ 1 / 2 + 14 * (300 : ℕ) / Fintype.card (ZMod 67) := by
  have hp : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  obtain ⟨χ, ψ, hχ, hq, hψ, h2, hm, hm2, hA, hdet, hD, hg, hcard, hM, -⟩ := LegMain.theorem3_odd_content
  exact ⟨χ, ψ, hχ, hq, hψ, hg,
    odd_failure_circuit χ ψ _ _ _ hχ hq hψ h2 hm hm2 hA hdet hD _ hg hcard (1 / 2) (by norm_num)
      (by norm_num) 300 hM⟩

/-- Without rank `n - 1` the embedding gate of the hyperplane circuit is not an isometry. -/
theorem odd_embedding_fails_without_rank {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    LegCirc.nrm (LegCirc4.push (LegCirc4.embed (0 : Fin 1 → F) (0 : Matrix (Fin 1) (Fin 1) F))
      (LegCirc3.unifN F 1)) = (Fintype.card F : ℝ) :=
  LegCirc4.embed_fails_without_rank

end U08T3
