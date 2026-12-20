import U01CM_Instances
import Units.T19_Pack_q5
import Units.T16_Pack_count

/-!
Run-level model cost for packings of five-sets. For p disjoint 5-sets, a profile
with p0 untouched sets, p1 singly hit sets and p2 doubly hit sets has 5 p0 + 4 p1 + 3 p2
free labels and hit probability `packP 5 p p0 p1 p2`, which lies in (0, 1].
The exponent bound `4^L / P <= (p+1)^4 (12.316^2)^p` gives
`2^L / sqrt P <= (p+1)^2 12.316^p`.
-/

namespace U01M6
noncomputable section

open U01CM

/-- The admissible profiles for five-sets. -/
def fiveValid (p : ℕ) (s : Profile) : Prop :=
  ∃ p0 p1 p2, p0 + p1 + p2 = p ∧ s = ⟨5*p0 + 4*p1 + 3*p2, Targets.packP 5 p p0 p1 p2⟩

theorem C6 {c : Parts} (a d n f p : ℕ)
    (hB : BBHT c (poly a d (n + f))) (hA : Reversible c (poly a d (n + f)))
    (hC : Counting c (poly a d (n + f))) :
    PackingBound c (poly a d (n + f)) 5 n f p 1 12.316 (((p : ℝ) + 1) ^ 2)
      (fun s => ∃ p0 p1 p2, p0 + p1 + p2 = p ∧
        s = ⟨5*p0 + 4*p1 + 3*p2, Targets.packP 5 p p0 p1 p2⟩) := by
  refine packing_bound hB hA hC 5 n f p 1 12.316 (((p : ℝ) + 1) ^ 2) _
    (by norm_num) (by positivity) ?_
  intro hp _
  obtain ⟨p0, p1, p2, hs, hpos, hx⟩ := Targets.pack_exponent_q5 p hp
  refine ⟨⟨5*p0 + 4*p1 + 3*p2, Targets.packP 5 p p0 p1 p2⟩, ⟨p0, p1, p2, hs, rfl⟩,
    hpos, (Targets.packP_pos_le_one 5 p p0 p1 p2 (by norm_num) hs).2, ?_⟩
  show (2 : ℝ) ^ (5*p0 + 4*p1 + 3*p2) / Real.sqrt (Targets.packP 5 p p0 p1 p2) ≤ _
  have h2 : (2 : ℝ) ^ (5*p0 + 4*p1 + 3*p2) = Real.sqrt ((4 : ℝ) ^ (5*p0 + 4*p1 + 3*p2)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
    exact (Real.sqrt_sq (by positivity)).symm
  rw [h2, ← Real.sqrt_div (by positivity)]
  calc _ ≤ Real.sqrt ((((p : ℝ) + 1) ^ 2 * 12.316 ^ p) ^ 2) := by
        apply Real.sqrt_le_sqrt
        refine hx.trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm p 2]
    _ = _ := Real.sqrt_sq (by positivity)
  
/-- The bound holds for unit costs and fails for the inflated scratch pool. -/
theorem C6_instance :
    Witness (fun c => PackingBound c 1 5 10 0 2 1 12.316 ((((2 : ℕ) : ℝ) + 1) ^ 2) (fiveValid 2)) := by
  apply witness
  · exact C6 0 0 10 0 2 unit_search unit_arithmetic unit_counting
  · exact packing_too_wide

/-- With base 1.9 in place of 12.316 no profile of six sets is admissible. -/
theorem C6_fail (s : Profile) (hs : fiveValid 6 s) :
    ¬ Estimate s ((((6 : ℕ) : ℝ) + 1) ^ 2 * 1.9 ^ 6) := by
  obtain ⟨p0, p1, p2, h, rfl⟩ := hs
  rintro ⟨hp, hu, hx⟩
  have hL : (2 : ℝ) ^ 18 ≤ 2 ^ (5*p0 + 4*p1 + 3*p2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq : Real.sqrt (Targets.packP 5 6 p0 p1 p2) ≤ 1 := Real.sqrt_le_one.mpr hu
  have hsp : 0 < Real.sqrt (Targets.packP 5 6 p0 p1 p2) := Real.sqrt_pos.mpr hp
  have : (2 : ℝ) ^ (5*p0 + 4*p1 + 3*p2) ≤ 2 ^ (5*p0 + 4*p1 + 3*p2) / Real.sqrt (Targets.packP 5 6 p0 p1 p2) :=
    le_div_self (by positivity) hsp hsq
  have h3 := hx
  simp only at h3
  norm_num at h3 hL
  linarith

end
end U01M6
