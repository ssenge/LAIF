import Mathlib
import CycE

/-!
# Theorem 20: arithmetic of `v_J`, the inequality of Lemma 11.12(c) and the key inequality of Step 2

With `w^2 = ϱ^2 / J`, `λ^2 = ϱ^2 (J+1)/J` and `B = v_J ν_c^(-1/J)`:
* `(1 + 1/J)^((j+1)/2) J^(1/2) ≤ v_J^j` for `j ≥ J` (Section 3.2);
* the inequality `nd(D)^j w ν ≤ λ^(j+1)` with `j ≥ J`, `ν_c ≤ ν ≤ 1` gives `nd(D) ≤ B ϱ` (Case B1);
* `nd(D) ≤ λ` gives `nd(D) ≤ B ϱ` (Case A).
-/

namespace U12XT20
open CycE

/-- `(J+1)^(J+1) / J^J` as the `2J`-th power of `v_J`. -/
lemma vJ_pow_two {J : ℕ} (hJ : 1 ≤ J) :
    vJ J ^ (2 * J) = ((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J := vJ_pow hJ

/-- Section 3.2: `v_J ≥ (1 + 1/J)^(1/2)`, in squared form `1 + 1/J ≤ v_J^2`. -/
lemma one_add_inv_le_vJ_sq {J : ℕ} (hJ : 1 ≤ J) : 1 + 1 / (J : ℝ) ≤ vJ J ^ 2 := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hv := vJ_pos hJ
  have h := vJ_pow hJ
  -- `(v^2)^J = (J+1)^(J+1)/J^J = (1+1/J)^J * (J+1)`
  have key : (1 + 1 / (J : ℝ)) ^ J ≤ (vJ J ^ 2) ^ J := by
    rw [← pow_mul, h]
    have : ((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J = (1 + 1 / (J : ℝ)) ^ J * ((J : ℝ) + 1) := by
      rw [pow_succ, one_add_div hJ0.ne', div_pow]
      field_simp
    rw [this]
    have : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith
    nlinarith [pow_pos (show (0 : ℝ) < 1 + 1 / (J : ℝ) by positivity) J]
  exact le_of_pow_le_pow_left₀ (by omega) (by positivity) key


/-- Section 3.2 (Lemma 11.12(c) of the cited source, in squared form): for integers `j ≥ J ≥ 1`,
`(1 + 1/J)^(j+1) * J ≤ v_J^(2j)`. -/
lemma lemma11_12c {J j : ℕ} (hJ : 1 ≤ J) (hj : J ≤ j) :
    (1 + 1 / (J : ℝ)) ^ (j + 1) * J ≤ vJ J ^ (2 * j) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hv := vJ_pow hJ
  have ha : 0 ≤ (1 + 1 / (J : ℝ)) ^ (j + 1) * J := by positivity
  have hb : 0 ≤ vJ J ^ (2 * j) := by have := vJ_pos hJ; positivity
  refine le_of_pow_le_pow_left₀ (n := J) (by omega) hb ?_
  have e1 : (vJ J ^ (2 * j)) ^ J = (((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J) ^ j := by
    rw [← pow_mul, mul_right_comm, pow_mul, hv]
  rw [e1]
  have hA : (0 : ℝ) < (J : ℝ) + 1 := by linarith
  have eL : ((1 + 1 / (J : ℝ)) ^ (j + 1) * J) ^ J
      = ((J : ℝ) + 1) ^ (J * j) * ((J : ℝ) + 1) ^ J / (J : ℝ) ^ (J * j) := by
    rw [one_add_div hJ0.ne', mul_pow, ← pow_mul, div_pow]
    have : (j + 1) * J = J * j + J := by ring
    rw [this, pow_add, pow_add]
    field_simp
  have eR : (((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J) ^ j
      = ((J : ℝ) + 1) ^ (J * j) * ((J : ℝ) + 1) ^ j / (J : ℝ) ^ (J * j) := by
    rw [div_pow, ← pow_mul, ← pow_mul]
    have : (J + 1) * j = J * j + j := by ring
    rw [this, pow_add]
  rw [eL, eR]
  have hle : ((J : ℝ) + 1) ^ J ≤ ((J : ℝ) + 1) ^ j :=
    pow_le_pow_right₀ (by linarith) hj
  have p1 : (0 : ℝ) < ((J : ℝ) + 1) ^ (J * j) := by positivity
  have p2 : (0 : ℝ) < (J : ℝ) ^ (J * j) := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle p1.le) p2.le

/-- Case A of Step 2: `nd(D) ≤ λ` with `λ^2 = ϱ^2 (J+1)/J` gives `nd(D) ≤ B ϱ`, where `B = v_J ν_c^(-1/J)`;
stated as `nd(D) ν_c^(1/J) ≤ v_J ϱ`. -/
lemma caseA {J : ℕ} (hJ : 1 ≤ J) {nd ϱ lam νc : ℝ} (hnd : 0 ≤ nd) (hϱ : 0 < ϱ)
    (hlam : lam ^ 2 = ϱ ^ 2 * (((J : ℝ) + 1) / J)) (hle : nd ≤ lam) (hνc : 0 < νc) (hνc1 : νc ≤ 1) :
    nd * νc ^ (1 / (J : ℝ)) ≤ vJ J * ϱ := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hr : νc ^ (1 / (J : ℝ)) ≤ 1 :=
    Real.rpow_le_one hνc.le hνc1 (by positivity)
  have hr0 : 0 ≤ νc ^ (1 / (J : ℝ)) := Real.rpow_nonneg hνc.le _
  have h1 := one_add_inv_le_vJ_sq hJ
  have hv := vJ_pos hJ
  have hsq : lam ^ 2 ≤ (vJ J * ϱ) ^ 2 := by
    rw [hlam, mul_pow]
    have : ((J : ℝ) + 1) / J = 1 + 1 / J := by field_simp
    rw [this]; nlinarith [sq_nonneg ϱ]
  have : lam ≤ vJ J * ϱ := le_of_sq_le_sq (by simpa using hsq) (by positivity)
  calc nd * νc ^ (1 / (J : ℝ)) ≤ nd * 1 := mul_le_mul_of_nonneg_left hr hnd
    _ ≤ vJ J * ϱ := by linarith

/-- Case B1 of Step 2: from `nd(D)^j w ν ≤ λ^(j+1)` (the inequality (11.3')) with `j ≥ J`, `ν_c ≤ ν`,
`w^2 = ϱ^2/J`, `λ^2 = ϱ^2 (J+1)/J`, conclude `nd(D) ν_c^(1/J) ≤ v_J ϱ`, i.e. `nd(D) ≤ B ϱ`. -/
lemma caseB1 {J j : ℕ} (hJ : 1 ≤ J) (hj : J ≤ j) {nd ϱ w lam ν νc : ℝ} (hnd : 0 ≤ nd) (hϱ : 0 < ϱ)
    (hw : 0 < w) (hw2 : w ^ 2 = ϱ ^ 2 / J) (hlam0 : 0 ≤ lam)
    (hlam : lam ^ 2 = ϱ ^ 2 * (((J : ℝ) + 1) / J))
    (hνc : 0 < νc) (hνc1 : νc ≤ 1) (hν : νc ≤ ν)
    (h : nd ^ j * w * ν ≤ lam ^ (j + 1)) :
    nd * νc ^ (1 / (J : ℝ)) ≤ vJ J * ϱ := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hj1 : 1 ≤ j := le_trans hJ hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hv := vJ_pos hJ
  -- squared form
  have h0 : 0 ≤ nd ^ j * w * ν := by have := hνc.trans_le hν; positivity
  have hsq : (nd ^ j * w * ν) ^ 2 ≤ (lam ^ (j + 1)) ^ 2 := pow_le_pow_left₀ h0 h 2
  have e1 : (lam ^ (j + 1)) ^ 2 = ϱ ^ (2 * j) * ϱ ^ 2 * (1 + 1 / (J : ℝ)) ^ (j + 1) := by
    rw [← pow_mul, mul_comm (j + 1) 2, pow_mul, hlam]
    have : ((J : ℝ) + 1) / J = 1 + 1 / J := by field_simp
    rw [this, mul_pow, ← pow_mul]; ring_nf
  have e2 : (nd ^ j * w * ν) ^ 2 = (nd ^ j * ν) ^ 2 * (ϱ ^ 2 / J) := by
    rw [mul_pow, mul_pow, hw2]; ring
  have key : (nd ^ j * ν) ^ 2 ≤ ϱ ^ (2 * j) * ((1 + 1 / (J : ℝ)) ^ (j + 1) * J) := by
    rw [e1, e2] at hsq
    have hp : 0 < ϱ ^ 2 / J := by positivity
    rw [← mul_le_mul_iff_of_pos_right hp]
    have : ϱ ^ (2 * j) * ((1 + 1 / (J : ℝ)) ^ (j + 1) * J) * (ϱ ^ 2 / J)
        = ϱ ^ (2 * j) * ϱ ^ 2 * (1 + 1 / (J : ℝ)) ^ (j + 1) := by field_simp
    rw [this]; exact hsq
  have l3 := lemma11_12c hJ hj
  have key2 : (nd ^ j * ν) ^ 2 ≤ (ϱ ^ j * vJ J ^ j) ^ 2 := by
    have : (ϱ ^ j * vJ J ^ j) ^ 2 = ϱ ^ (2 * j) * vJ J ^ (2 * j) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2]
    rw [this]
    exact key.trans (mul_le_mul_of_nonneg_left l3 (by positivity))
  have k3 : nd ^ j * ν ≤ ϱ ^ j * vJ J ^ j :=
    le_of_sq_le_sq key2 (by positivity)
  have k4 : nd ^ j * νc ≤ (vJ J * ϱ) ^ j := by
    calc nd ^ j * νc ≤ nd ^ j * ν := mul_le_mul_of_nonneg_left hν (by positivity)
      _ ≤ _ := k3
      _ = (vJ J * ϱ) ^ j := by rw [mul_pow]; ring
  -- take j-th roots
  have hr : νc ^ (1 / (J : ℝ)) ≤ νc ^ (1 / (j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hνc hνc1
      (one_div_le_one_div_of_le hJ0 (by exact_mod_cast hj))
  have hnj : (nd * νc ^ (1 / (j : ℝ))) ^ j = nd ^ j * νc := by
    rw [mul_pow, ← Real.rpow_natCast (νc ^ (1 / (j : ℝ))) j, ← Real.rpow_mul hνc.le]
    have : 1 / (j : ℝ) * (j : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hfin : nd * νc ^ (1 / (j : ℝ)) ≤ vJ J * ϱ := by
    refine le_of_pow_le_pow_left₀ (n := j) (by omega) (by positivity) ?_
    rw [hnj]; exact k4
  calc nd * νc ^ (1 / (J : ℝ)) ≤ nd * νc ^ (1 / (j : ℝ)) := mul_le_mul_of_nonneg_left hr hnd
    _ ≤ _ := hfin

end U12XT20
