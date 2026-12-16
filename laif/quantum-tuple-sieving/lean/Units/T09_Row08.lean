import Mathlib
import TupC1

/-! # Unit T09_Row08: table row of Theorem 1, part 2, memory 0.18, exact memory bound

The configuration has rational cosines given to seven decimals so that the chain closes and the memory bound
holds exactly. Method: the rational interval check `TupC1.rowCheck` closed by `decide +kernel`, then
`TupC1.rowCheck_sound`. -/
namespace Targets.T09
open TupC1

theorem row08_check : rowCheck (1800 / 10000 : ℚ) (288085 / 1000000 : ℚ)
    [((99999999999999 / 100000000000000 : ℚ), (50000000000001 / 50000000000000 : ℚ)), ((2206366062103 / 2000000000000 : ℚ), (861861743009 / 781250000000 : ℚ)), ((57128309870139 / 50000000000000 : ℚ), (2856415493507 / 2500000000000 : ℚ))]
    [(489367 / 1250000 : ℚ), (2065739 / 5000000 : ℚ), (5712831 / 10000000 : ℚ)]
    [(308039 / 1000000 : ℚ), (71301 / 200000 : ℚ), (71301 / 200000 : ℚ)] = true := by decide +kernel

/-- Row 0.18 of the table with memory bound exactly 0.18 and time at most 0.288084 plus $10^{-6}$. -/
theorem row08_exact :
    ∃ ts cs : List ℝ, ts.length = 3 ∧ RowCert (1800/10000 : ℝ) (288085/1000000 : ℝ) ts cs := by
  refine ⟨qcast [(489367 / 1250000 : ℚ), (2065739 / 5000000 : ℚ), (5712831 / 10000000 : ℚ)],
    qcast [(308039 / 1000000 : ℚ), (71301 / 200000 : ℚ), (71301 / 200000 : ℚ)], rfl, ?_⟩
  have h := rowCheck_sound _ _ _ _ _ row08_check
  convert h using 1 <;> norm_num

/-- Non-vacuity, instance: the same shape of statement holds for the row at memory 0.1775 (row 7 of `TupC1`). -/
theorem row08_nonvac_instance :
    ∃ ts cs : List ℝ, ts.length = 3 ∧ RowCert (1775/10000 : ℝ) (289560/1000000 : ℝ) ts cs :=
  ⟨_, _, rfl, row7⟩

/-- Non-vacuity, failing case: a chain with cosines $0.9$ has memory exponent above 0.18, so no bucket cosines make
it a certified row at this memory. -/
theorem row08_nonvac_fail (cs : List ℝ) :
    ¬ RowCert (1800/10000 : ℝ) (288085/1000000 : ℝ) [(9:ℝ)/10, 9/10, 9/10] cs := by
  intro h
  have hm := h.mem
  have h19 : Real.log (1 - (9/10 : ℝ) ^ 2) ≤ (1 - (9/10 : ℝ) ^ 2) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [memExp, capSum, capExp, lg2, List.length_cons, List.length_nil] at hm
  generalize hL : Real.log (1 - (9/10 : ℝ) ^ 2) = L at hm h19
  norm_num at h19
  have hq : L / Real.log 2 ≤ -(81/100) / Real.log 2 := div_le_div_of_nonneg_right h19 h2p.le
  have hq2 : -(81/100) / Real.log 2 < -(81/100) / 0.6931471808 := by
    rw [div_lt_div_iff₀ h2p (by norm_num)]
    nlinarith
  have e : (-(81/100) / (0.6931471808:ℝ)) < -1.1 := by norm_num
  have hfin : (-(2⁻¹ * (L / Real.log 2)) + (-(2⁻¹ * (L / Real.log 2)) + -(2⁻¹ * (L / Real.log 2)))) / 3
      = -(2⁻¹ * (L / Real.log 2)) := by ring
  push_cast at hm
  linarith

end Targets.T09
