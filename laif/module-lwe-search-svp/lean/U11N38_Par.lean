import Mathlib
import U11N38_K3
import U11N25_Main
import U11N24_Main
import U11N20_Main
import U11NV_Main

/-!
# Parameters of the instance at `c = 32`

The threshold `thetaC` is chosen so that the gap parameter `ϖ = varpiOf 2 thetaC` satisfies the
parameter relation `GapParam δ0 ϖ` of the solver advantage and `ϖ ≤ hh 2`. The smoothing level
`epsC = epsSmOf 16 2 5 thetaC` then satisfies `epsP ≤ 1/3`, `epsC ≤ 1/12`, and the lattice scale
`KOf` makes the smoothness window `√(ln(2.001/ε)/π) ≤ (K + 6)/2` hold.
-/

noncomputable section

namespace U11N38

/-- The right-hand side of `GapParam` at the advantage `δ0` of the solver experiments. -/
def gapG : ℝ :=
  Real.log ((1 + 0.9 * U11N35.δ0) / 2) - Real.log ((1 + U11N35.δ0 / 10) / 2)

lemma gapG_pos : 0 < gapG := by
  have h0 := U11N35.delta_pos
  have h1 := U11N35.delta_le_one
  unfold gapG
  exact sub_pos.2 (Real.log_lt_log (by linarith) (by linarith))

lemma hh2_pos : 0 < U11G.hh 2 := U11N14.hh_pos_of_two_le le_rfl

/-- The target gap parameter. -/
def v0 : ℝ := min gapG (U11G.hh 2)

lemma v0_pos : 0 < v0 := lt_min gapG_pos hh2_pos

lemma v0_le_gap : v0 ≤ gapG := min_le_left _ _

lemma v0_le_hh : v0 ≤ U11G.hh 2 := min_le_right _ _

/-- The threshold `θ0` of the round family with `varpiOf 2 θ0 = v0`. -/
def thetaC : ℝ := (v0 / (2 * U11G.hh 2)) ^ 2

lemma thetaC_pos : 0 < thetaC :=
  pow_pos (div_pos v0_pos (by linarith [hh2_pos])) 2

lemma varpi_thetaC : U11N18.varpiOf 2 thetaC = v0 := by
  have h := hh2_pos
  unfold U11N18.varpiOf thetaC
  rw [Real.sqrt_sq (div_pos v0_pos (by linarith)).le]
  field_simp

lemma gapParam_thetaC : U11N20.GapParam U11N35.δ0 (U11N18.varpiOf 2 thetaC) := by
  rw [varpi_thetaC]
  exact v0_le_gap

/-- The smoothing level. -/
def epsC : ℝ := U11N24.epsSmOf U11NV.par16.n 2 5 thetaC

lemma epsC_spec : U11N24.SmoothOK U11NV.par16.n 2 5 thetaC epsC :=
  U11N24.epsSmOf_spec (by rw [U11NV.par16_n]; norm_num) le_rfl (by norm_num) thetaC_pos

lemma epsC_pos : 0 < epsC := epsC_spec.1

lemma epsC_lt_one : epsC < 1 := epsC_spec.2.1

lemma epsC_le : epsC ≤ 1 / 12 := by
  have h3 := epsC_spec.2.2.1
  unfold U11H2.epsP at h3
  rw [U11NV.par16_n] at h3
  have hb := one_add_mul_le_pow (a := epsC) (by linarith [epsC_pos]) 16
  norm_num at hb
  linarith

lemma epsC_third : U11H2.epsP epsC U11NV.par16.n ≤ 1 / 3 := by
  have h := epsC_spec.2.2.2
  rw [varpi_thetaC] at h
  refine h.trans ?_
  have hh := hh2_pos
  have hv := v0_le_hh
  have hn : (1 : ℝ) ≤ ((U11NV.par16.n : ℕ) : ℝ) := by rw [U11NV.par16_n]; norm_num
  have hnpos : (0 : ℝ) < ((U11NV.par16.n : ℕ) : ℝ) := by linarith
  have hn3 : (1 : ℝ) ≤ ((U11NV.par16.n : ℕ) : ℝ) ^ 3 := one_le_pow₀ hn
  have hD : 0 < 100000 * ((U11NV.par16.n : ℕ) : ℝ) ^ 3 * ((5 : ℕ) : ℝ) * U11G.hh 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hnpos 3)) (by norm_num)) hh
  rw [div_le_iff₀ hD]
  have := mul_le_mul_of_nonneg_right hn3 hh.le
  push_cast
  nlinarith [this, hv]

/-- The lattice scale index: `s = K + 6` with `√(ln(2.001/ε)/π) ≤ s/2`. -/
def KOf : ℕ := ⌈2 * Real.sqrt (Real.log (2.001 / epsC) / Real.pi)⌉₊

lemma KOf_window : Real.sqrt (Real.log (2.001 / epsC) / Real.pi) ≤ U11N35.sK KOf / 2 := by
  have h := Nat.le_ceil (2 * Real.sqrt (Real.log (2.001 / epsC) / Real.pi))
  unfold U11N35.sK
  have hK : (KOf : ℝ) = (⌈2 * Real.sqrt (Real.log (2.001 / epsC) / Real.pi)⌉₊ : ℝ) := rfl
  rw [hK]
  linarith

/-- The family of solver experiments of the instance. -/
def SFK : U11N25.SFam2 U11NV.lat16 1 U11NV.par16.n 2 :=
  fun _ _ _ j u => U11N35.expUK KOf epsC epsC_pos epsC_le (u j)

end U11N38

end
