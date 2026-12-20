import U05M2_Main
import U05CM_Content

/-!
# Instance of the free-constant Theorem 1

Order finding with success probability `1/4` and an extraction with success
probability `1/4`, below the threshold `1/2` of the fixed-constant interface.
-/

namespace U05CM
open U05C2

/-- Zero costs with order-finding success probability `1/4`. -/
noncomputable def P4 : Prims := { P0 with pc1 := 1 / 4 }

/-- Extraction with success probability `1/4` and unit cost per element. -/
noncomputable def A4 : Small where
  p := 1 / 4
  attempt := fun m _ _ => m
  check := fun m _ _ => m

theorem P4_costs : ReductionCostsC (1 / 4) P4 := by
  have h := cited_zero
  obtain ⟨⟨U, hU, hc⟩, _, _⟩ := h.order
  exact ⟨⟨⟨U, hU, hc⟩, by norm_num [P4], by norm_num [P4]⟩, by norm_num [P4],
    h.step, h.sqedf, h.arith⟩

theorem A4_bound : SmallDegreeBoundC (1 / 4) 0 A4 := by
  refine ⟨le_rfl, by norm_num [A4], _, bnd_const 1 zero_le_one, ?_⟩
  intro n m t L _ _ _ _
  simp [A4]

theorem A4_checked : checked A4 2 2 (fieldLog 2) = 16 := by
  simp only [checked, A4]
  rw [repeatCost_eq (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)]
  norm_num

/-- The free-constant theorem holds on a concrete instance with `c0 = p0 = 1/4`, and
this instance lies outside the fixed-constant interfaces. -/
theorem theorem1_c0_content :
    ReductionCostsC (1 / 4) P4 ∧ SmallDegreeBoundC (1 / 4) 0 A4 ∧
    ¬ ReductionCosts P4 ∧ ¬ SmallDegreeBound 0 A4 ∧
    checked A4 2 2 (fieldLog 2) = 16 ∧
    TimeBoundsC (1 / 4) 0 P4 A4 ∧ TypicalC (1 / 4) 0 P4 A4 splitShape := by
  have H := theorem1_c0 (le_refl (0 : ℝ)) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4) P4 P4_costs A4 A4_bound splitShape split_tail
  refine ⟨P4_costs, A4_bound, ?_, ?_, A4_checked, H.1, H.2.1⟩
  · intro h
    have := h.2.1
    norm_num [P4] at this
  · intro h
    have := h.1
    norm_num [A4] at this

/-- Without a positive success probability the checked cost is `0`, below the cost
`2` of one attempt with its check, so the hypothesis `0 < p0` is needed. -/
theorem p0_needed :
    checked ⟨0, fun _ _ _ => 1, fun _ _ _ => 1⟩ 2 2 (fieldLog 2) = 0 ∧
    (0 : ℝ) < (⟨0, fun _ _ _ => 1, fun _ _ _ => 1⟩ : Small).attempt 2 2 (fieldLog 2) +
      (⟨0, fun _ _ _ => 1, fun _ _ _ => 1⟩ : Small).check 2 2 (fieldLog 2) := by
  refine ⟨checked_zero_p _ _ _, ?_⟩
  norm_num

end U05CM
