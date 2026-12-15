import CollList.SearchLoop
import CollList.Content

/-!
# Non-vacuity of the search loop bound

* The specification `PhaseSearchSpec` is satisfied by a concrete answer law.
* Without it the cost bound fails: if every level returns `none`, the loop with fuel `10` costs `8184` in a case
  where the bound of `search_expCost` is below `472`.
-/

namespace CollList

open QueryModel QueryModel.Prog
open scoped ENNReal

/-- A level law that always finds something meets the specification. -/
theorem phaseSpec_content (f : ℕ → ℕ) : PhaseSearchSpec f (fun _ => PMF.pure (some ∅)) := by
  intro D s i _ _ _
  simp

/-- With levels that never find anything, the loop costs `2 c (2^{fuel+1} - 2)` for `c = κ (⌊√s⌋ + 1)`. -/
theorem searchLoop_never (D : Finset ℕ) (s κ : ℕ) :
    ∀ fuel i, expCost (fun _ => PMF.pure none) (levelCost κ) (searchLoop D s i fuel) =
      ∑ j ∈ Finset.range fuel, 2 * ((levelCost κ ⟨D, s, i + j⟩ : ℕ) : ℝ≥0∞) := by
  intro fuel
  induction fuel with
  | zero => intro i; simp [searchLoop, expCost_pure]
  | succ fuel ih =>
    intro i
    rw [searchLoop_step, ih (i + 1), Finset.sum_range_succ']
    simp only [PMF.pure_apply_self, one_mul, add_zero]
    have e : ∑ j ∈ Finset.range fuel, 2 * ((levelCost κ ⟨D, s, i + (j + 1)⟩ : ℕ) : ℝ≥0∞) =
        ∑ j ∈ Finset.range fuel, 2 * ((levelCost κ ⟨D, s, i + 1 + j⟩ : ℕ) : ℝ≥0∞) :=
      Finset.sum_congr rfl fun j _ => by rw [show i + (j + 1) = i + 1 + j by omega]
    rw [e]
    ring

theorem markedCount_half : markedCount (Finset.range 4) (fun x : ℕ => x / 2) 2 = 2 := by
  rw [markedCount_eq']
  decide +kernel

/-- The cost bound needs the specification: in an instance with marked fraction `1/3`, levels that never find
anything give expected cost `8184` for fuel `10`, above the bound `544 ≥ 136 · 2 / √(1/3)`. -/
theorem searchLoop_needs_spec :
    ¬ (expCost (fun _ => PMF.pure none) (levelCost 1) (searchLoop (Finset.range 4) 2 1 10) ≤
      ENNReal.ofReal (136 * (((1 * (Nat.sqrt 2 + 1) : ℕ)) : ℝ) /
        Real.sqrt (markedFrac (fun x : ℕ => x / 2) (Finset.range 4) 2))) := by
  intro h
  rw [searchLoop_never] at h
  have hval : (∑ j ∈ Finset.range 10, 2 * ((levelCost 1 ⟨Finset.range 4, 2, 1 + j⟩ : ℕ) : ℝ≥0∞)) = 8184 := by
    simp [Finset.sum_range_succ, levelCost]
    norm_num
  rw [hval] at h
  have hmf : markedFrac (fun x : ℕ => x / 2) (Finset.range 4) 2 = 1 / 3 := by
    unfold markedFrac
    rw [markedCount_half]
    simp [Nat.choose]
    norm_num
  rw [hmf] at h
  have hs : Nat.sqrt 2 = 1 := by decide +kernel
  rw [hs] at h
  have hsq : (1 : ℝ) / 2 ≤ Real.sqrt (1 / 3) := by
    rw [show (1 : ℝ) / 2 = Real.sqrt (1 / 4) by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hle : 136 * (((1 * (1 + 1) : ℕ)) : ℝ) / Real.sqrt (1 / 3) ≤ 544 := by
    rw [div_le_iff₀ (by linarith)]
    push_cast
    nlinarith
  have h8 : ((8184 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal 544 := by
    refine le_trans (by exact_mod_cast h) (ENNReal.ofReal_le_ofReal hle)
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h8
  norm_num at h8

end CollList
