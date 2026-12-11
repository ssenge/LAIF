import OneLocal.Certificate
import OneLocal.CertData2

/-!
# Rational certificate for `41 ≤ q ≤ 116`

The same finite check as in `OneLocal.Certificate`, applied to the data `certData2`.
-/

namespace OneLocal.Cert

open Real

set_option maxRecDepth 1000000 in
/-- The finite check for `41 ≤ q ≤ 116`, evaluated by the kernel. -/
theorem data2_ok : certData2.all entryOK = true := by decide +kernel

/-- Every `41 ≤ q ≤ 116` has an entry. -/
theorem data2_covers : (List.range' 41 76).all (fun q => certData2.any (fun e => e.1 = q)) = true := by
  decide +kernel

/-- **Certificate, middle range.** For every `41 ≤ q ≤ 116` there are angles `g, β` at which the depth-one
QAOA value exceeds `√(q/2) · |2Φ(t) - 1|^(q-1) · 2φ(t)` for every threshold `t`. -/
theorem certificate_mid (q : ℕ) (h41 : 41 ≤ q) (h116 : q ≤ 116) :
    ∃ g β : ℝ, ∀ t : ℝ, √((q : ℝ) / 2) * prof q t < qaoaVal q g β := by
  have hcov := data2_covers
  rw [List.all_eq_true] at hcov
  have hmem : q ∈ List.range' 41 76 := by rw [List.mem_range'_1]; omega
  have hany := hcov q hmem
  rw [List.any_eq_true] at hany
  obtain ⟨⟨q', gN, uN, BN, pts⟩, hin, hq'⟩ := hany
  simp only [decide_eq_true_eq] at hq'
  subst hq'
  have hok := (List.all_eq_true.mp data2_ok) _ hin
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h0, hcells⟩, htail⟩, hq⟩ := hok
  refine ⟨((gN : ℚ) / 1000 : ℚ), arctan (((uN : ℚ) / 10000 : ℚ) : ℝ), fun t => ?_⟩
  have hp := prof_le q' ((BN : ℚ) / 2 ^ 20) (ptsQ pts) h0 hcells htail t
  have hb := qaoa_beats q' (by omega) _ _ _ hq
  calc √((q' : ℝ) / 2) * prof q' t ≤ √((q' : ℝ) / 2) * (((BN : ℚ) / 2 ^ 20 : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
    _ < _ := hb

end OneLocal.Cert
