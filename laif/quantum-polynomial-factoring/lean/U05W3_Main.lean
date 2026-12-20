import U05W3_Link

namespace U05W3
open scoped ENNReal

theorem half_le_one : (2⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)

/-- Non-vacuity: a loop stopping with probability `1/2` and charging `3` per round costs `6`. -/
theorem ert_half_loop : ert (.until 2⁻¹ half_le_one (.charge 3)) = 6 := by
  rw [ert_until_gen, ert]
  rw [inv_inv]
  norm_num

/-- A loop that never stops over a free body costs nothing. -/
theorem ert_until_zero_skip : ert (.until 0 zero_le_one .skip) = 0 := by
  rw [ert_until_gen]; simp [ert]

/-- A loop that never stops over a priced body costs `⊤`. -/
theorem ert_until_zero_charge : ert (.until 0 zero_le_one (.charge 1)) = ⊤ := by
  rw [ert_until_gen]; simp [ert]

/-- The loop costs strictly more than one round when the stopping probability is below one. -/
theorem ert_until_ne_body {p : ℝ≥0∞} (hp : p < 1) :
    ert (.until p hp.le (.charge 1)) ≠ ert (.charge 1) := by
  rw [ert_until_gen]
  simp only [ert, one_mul]
  exact (ENNReal.one_lt_inv.2 hp).ne'

/-- Non-vacuity of the link: a concrete trial with success probability `1/2`, attempt cost `2`,
check cost `1`. -/
noncomputable def sampleSmall : U05CM.Small where
  p := 1 / 2
  attempt := fun _ _ _ => 2
  check := fun _ _ _ => 1

theorem sample_checked : U05CM.checked sampleSmall 0 0 0 = 6 := by
  unfold U05CM.checked
  rw [U05C2.repeatCost_eq (by simp [sampleSmall]) (by simp [sampleSmall] ; norm_num)]
  simp [sampleSmall]; norm_num

theorem ert_sample : ert (checkedProg sampleSmall 0 0 0 (by simp [sampleSmall]; norm_num)) = 6 := by
  rw [ert_checkedProg _ _ _ _ (by simp [sampleSmall]) (by simp [sampleSmall]; norm_num)
    (by simp [sampleSmall]; norm_num), sample_checked]
  norm_num

/-- Non-vacuity for the list sum. -/
theorem ert_seqList_sample :
    ert (seqList [.charge 1, .charge 2, .until 2⁻¹ half_le_one (.charge 3)]) = 9 := by
  rw [ert_seqList]
  have h1 : ert (.charge 1) = 1 := rfl
  have h2 : ert (.charge 2) = 2 := rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ert_half_loop, h1, h2]
  norm_num

/-- Non-vacuity for scaling and monotonicity. -/
theorem ert_scale_sample : ert ((Prog.until 2⁻¹ half_le_one (.charge 3)).map (2 * ·)) = 12 := by
  rw [ert_scale, ert_half_loop]; norm_num

theorem ert_mono_sample :
    ert ((Prog.charge 1).map (fun x => x)) ≤ ert ((Prog.charge 1).map (fun x => 2 * x)) :=
  ert_mono (fun x => by
    calc x = 1 * x := (one_mul x).symm
      _ ≤ 2 * x := by gcongr; norm_num) _

end U05W3
