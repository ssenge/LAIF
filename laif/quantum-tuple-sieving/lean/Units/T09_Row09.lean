import Mathlib
import TupC1

/-! # Unit T09_Row09: table row of Theorem 1, part 2, memory 0.1825, exact memory bound

Statement. For the table of README Section 3 the entry at memory 0.1825 is
the time 0.287445 with k = 4 (chain of three levels). Here the configuration is required to have memory exponent at
most 0.1825 itself, with no slack in the memory, and cost formula value at most the listed time plus the rounding unit
$10^{-6}$ of the six-decimal table (the same convention as the rows 1 to 7 of `TupC1`). The configuration
is a pair of lists of cosines `(ts, cs)`: chain cosines and bucket cosines. `TupC1.RowCert` contains: levels
admissible, the chain closes ($|s_k| \le 1$), memory exponent `memExp ts` at most the row memory, the cost regime
(at most one completion per prefix in expectation), and `timeK` at most the row time.
Proof: README Sections 2 and 3 (cost formula, table), the accompanying notes
(Model, Curve); the configuration has rational cosines given to seven decimals
so that the chain closes and the memory bound holds exactly (as in the rows of `TupC1`).
Library: `TupC1` (RowCert, rational interval enclosures of log via `TupC1Enc`, `decide +kernel` row check).
-/
namespace Targets.T09
open TupC1

theorem row09_check : rowCheck (1825/10000 : ℚ) (287446/1000000 : ℚ)
    [((99999999999999 / 100000000000000 : ℚ), (100000000000001 / 100000000000000 : ℚ)), ((108717247941621 / 100000000000000 : ℚ), (54358623970811 / 50000000000000 : ℚ)), ((112503383348569 / 100000000000000 : ℚ), (112503383348571 / 100000000000000 : ℚ))]
    [(102257 / 250000 : ℚ), (105347 / 250000 : ℚ), (562517 / 1000000 : ℚ)]
    [(12771 / 40000 : ℚ), (347443 / 1000000 : ℚ), (347443 / 1000000 : ℚ)] = true := by decide +kernel


/-- Row 0.1825 of the table with memory bound exactly 0.1825 and time at most 0.287445 plus $10^{-6}$. -/
theorem row09_exact :
    ∃ ts cs : List ℝ, ts.length = 3 ∧ RowCert (1825/10000 : ℝ) (287446/1000000 : ℝ) ts cs := by
  have h := rowCheck_sound _ _ _ _ _ row09_check
  refine ⟨[(409028:ℝ)/1000000, (421388:ℝ)/1000000, (562517:ℝ)/1000000],
    [(319275:ℝ)/1000000, (347443:ℝ)/1000000, (347443:ℝ)/1000000], rfl, ?_⟩
  convert h using 1 <;> norm_num [qcast]

/-- Non-vacuity, instance: the same shape of statement holds for the row at memory 0.1775 (row 7 of `TupC1`). -/
theorem row09_nonvac_instance :
    ∃ ts cs : List ℝ, ts.length = 3 ∧ RowCert (1775/10000 : ℝ) (289560/1000000 : ℝ) ts cs := by
  exact ⟨_, _, rfl, row7⟩

/-- Non-vacuity, failing case: a chain with cosines $0.9$ has memory exponent above 0.1825, so no bucket cosines make
it a certified row at this memory. -/
theorem row09_nonvac_fail (cs : List ℝ) :
    ¬ RowCert (1825/10000 : ℝ) (287446/1000000 : ℝ) [(9:ℝ)/10, 9/10, 9/10] cs := by
  intro h
  have hm := h.mem
  have h2 : Real.log 2 > 0 := Real.log_pos (by norm_num)
  have h19 : Real.log (1 - (9/10:ℝ)^2) < -Real.log 2 := by
    rw [← Real.log_inv]; exact Real.log_lt_log (by norm_num) (by norm_num)
  simp only [memExp, capSum, capExp, lg2, List.length_cons, List.length_nil] at hm
  have : -(1/2 * (Real.log (1 - (9/10:ℝ)^2) / Real.log 2) + (1/2 * (Real.log (1 - (9/10:ℝ)^2) / Real.log 2) + (1/2 * (Real.log (1 - (9/10:ℝ)^2) / Real.log 2) + 0))) / ((0:ℕ)+1+1+1 : ℝ) = -(1/2 * (Real.log (1 - (9/10:ℝ)^2) / Real.log 2)) := by ring
  norm_num at hm
  have h3 : Real.log (1 - (9/10:ℝ)^2) / Real.log 2 < -1 := by rw [div_lt_iff₀ h2]; linarith
  norm_num at h3 hm
  nlinarith [h3]

end Targets.T09
