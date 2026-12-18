import Mathlib
import CycF
import U12Q4_Main

/-! # Non-vacuity of the subspace avoidance arithmetic

A concrete instance (`δ = 1/2`, `n = 2`, `m = 1`, conductor `4`) in which all hypotheses of
`subspace_avoidance_arith` hold, and cases showing that the conclusions fail when a hypothesis
is dropped or when the factor `0.99` is replaced by `0.5`.
-/

open Matrix Polynomial

namespace U12Q4

/-- The one-point probability space. -/
noncomputable def unitW : Wts Unit where
  w := fun _ => 1
  nonneg := fun _ => zero_le_one
  sum_one := by simp

lemma unitW_ex (f : Unit → ℝ) : unitW.ex f = f () := by simp [Wts.ex, unitW]

lemma unitW_pr_false : unitW.pr (fun _ => False) = 0 := by
  simp [Wts.pr, unitW_ex, ind]

lemma unitW_pr_false' (A : Unit → Prop) (h : ¬ A ()) : unitW.pr A = 0 := by
  simp [Wts.pr, unitW_ex, ind, h]

/-- The diagonal random matrix `diag(1/4, 0)`. -/
noncomputable def Rnv : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 0; 0, 0]

lemma exM_Rnv : exM unitW (fun _ : Unit => Rnv) = Rnv := by
  ext i j; simp [exM, unitW_ex]

/-- The full instantiation of `subspace_avoidance_arith`. -/
theorem nonvac_main :
    let T := Tthr 2 1 (1 / 2) 0 1
    494 / 1000 * (1 / 2 : ℝ) ≤ trace (exM unitW (trunc (fun ω : Unit => T < (fun _ => (0:ℝ)) ω ∨
        T < (fun _ => (0:ℝ)) ω) (fun _ => Rnv))) + 10 * 0 ∧
    11 / 10 * (4 / 10 * (1 / 2 : ℝ)) ≤ (1 - 0) * trace (exM unitW (trunc (fun ω : Unit =>
        T < (fun _ => (0:ℝ)) ω ∨ T < (fun _ => (0:ℝ)) ω) (fun _ => Rnv))) + 10 * ((1 - 0) * 0) ∧
    ∀ w : Fin 2 → ℝ, w 0 = 0 → CycF.nrm (w ᵥ* ((1 - 0 : ℝ) • exM unitW (trunc (fun ω : Unit =>
        T < (fun _ => (0:ℝ)) ω ∨ T < (fun _ => (0:ℝ)) ω) (fun _ => Rnv)))) ≤
      (4 / 10 * (1 / 2 : ℝ)) / (200 * ((2 : ℕ) : ℝ) ^ 2) * CycF.nrm w := by
  intro T
  obtain ⟨ζ, hζ, hΦ, -⟩ := CycF.lemma24_hyp_nonvacuous
  have hTr : CycF.TraceFormula 4 1 (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 :=
    CycF.traceFormula_four
  have hζ' : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![0, -1; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hΦ' : aeval (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) (cyclotomic 4 ℝ) = 0 := by
    rw [CycF.cyclotomic_four_real]
    simp only [map_add, map_pow, aeval_X, map_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hexpr : ∀ (f : Unit → ℝ), unitW.ex f = f () := unitW_ex
  have hpf : unitW.pr (fun ω : Unit => False) = 0 := unitW_pr_false
  have hfn : fnsq Rnv = 1 / 16 := by
    simp [fnsq, Rnv, Fin.sum_univ_two]; norm_num
  have trR : trace Rnv = 1 / 4 := by simp [Rnv, trace_fin_two]
  have h1 : trace (exM unitW (fun _ : Unit => Rnv)) =
      (unitW.ex (fun ω => trace ((1 : Matrix (Fin 2) (Fin 2) ℝ) * R0 2 (ind (fun _ : Unit => False) ω) 1
        (0 : Fin 2 → ℝ) (CycF.Sigma (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
          (fun _ : Fin 1 => (X : ℝ[X]))))) +
        (1 / 2 - unitW.pr (fun _ : Unit => False))) / 2 := by
    rw [exM_Rnv, trR, unitW_ex, hpf]
    simp [R0, ind]
    norm_num
  have h2 : (0 : ℝ) = 1 / 2 * unitW.pr (fun ω : Unit => False ∧ ¬ bigEv (fun _ : Unit => False) 2 1
      (fun _ => (0 : ℝ)) ω ∧ ¬ (fun _ : Unit => False) ω) :=
    by rw [unitW_pr_false' _ (by simp)]; norm_num
  have h3 : Lemma56Hyp unitW (fun _ : Unit => False) (fun _ : Unit => False) (fun _ : Unit => ()) := by
    intro z; rw [unitW_pr_false' _ (by simp), unitW_pr_false' _ (by simp)]; norm_num
  have h4 : LargeWidthsHyp 2 1 0 (1 / 2) (1 / 2) := by simp [LargeWidthsHyp]
  have h5 : unitW.ex (fun ω => fnsq ((fun _ : Unit => Rnv) ω)) ≤ 1 * (0 + 1) ^ 2 * (((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) ^ 2 := by
    rw [unitW_ex]; show fnsq Rnv ≤ _; rw [hfn]; norm_num
  have h6 : Fact23cHyp unitW (fun _ : Unit => (0 : ℝ)) (1 * 2) := by
    unfold Fact23cHyp; rw [unitW_ex]; norm_num
  have h9 : ∀ w : Fin 2 → ℝ, w 0 = 0 → CycF.nrm (w ᵥ* exM unitW (fun _ : Unit => Rnv)) ≤
      1 / 10 ^ 4 * (1 / 2) / ((2 : ℕ) : ℝ) ^ 2 * CycF.nrm w := by
    intro w hw
    rw [exM_Rnv]
    have : w ᵥ* Rnv = 0 := by
      ext j; fin_cases j <;> simp [Rnv, vecMul, dotProduct, Fin.sum_univ_two, hw]
    rw [this]
    have : CycF.nrm (0 : Fin 2 → ℝ) = 0 := by simp [CycF.nrm, CycF.nsq]
    rw [this]; exact mul_nonneg (by positivity) (CycF.nrm_nonneg w)
  have key := subspace_avoidance_arith (Ω := Unit) (Z := Unit) (n := 2) (m := 1) (c := 4) (k' := 1)
    (mz := 1) (by norm_num) (by norm_num) (by norm_num) (δ := 1 / 2) (ε := 0) (Υ := 0) (C0 := 1)
    (T := T) (s := 1) (b := 2) (β2 := 1) (τ2 := 2) (pFail := 0) (pS := 0) (Fp := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (!![0, -1; 1, 0]) 1 hζ' hΦ' hTr unitW (fun _ => False) (fun _ => False) (fun _ => ())
    (fun _ _ => X) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (by intro ω h; exact h.elim) (by intro ω; simp) (by intro ω; simp)
    (fun _ => Rnv) (fun _ => 0) (fun _ => 0) h1 h2 h3 h4 h5 h6 h6 (le_refl _) (fun w => w 0 = 0) h9 ⟨le_refl _, by norm_num⟩
  exact key
/-- Dropping the large widths hypothesis: the other hypotheses of the chain hold for
`Q = F = Fp = 0`, `tr E[R] = p_S = 0`, but the conclusion `0.495 δ ≤ tr E[R] + 10 p_S` fails
for `δ = 1/2`. -/
theorem fails_without_large_widths :
    ∃ Q F Fp trE pS : ℝ, 0 ≤ Q ∧ 0 ≤ F ∧
      4 / 5 * (2 * Real.pi * Q - F) + 1 / 2 * (Fp - F) ≤ trE ∧
      1 / 2 * (28 / 100 * F - Q) ≤ pS ∧ ¬ (99 / 100 * (1 / 2 : ℝ) ≤ Fp) ∧
      ¬ (495 / 1000 * (1 / 2 : ℝ) ≤ trE + 10 * pS) :=
  ⟨0, 0, 0, 0, 0, le_refl _, le_refl _, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Dropping the avoidance hypothesis (Lemma 5.6): with `F = Fp = 1/2`, `Q = 0` and
`tr E[R]` equal to its lower bound, `p_S = 0` the conclusion fails. -/
theorem fails_without_avoidance :
    ∃ Q F Fp trE pS : ℝ, 0 ≤ Q ∧ 0 ≤ F ∧
      4 / 5 * (2 * Real.pi * Q - F) + 1 / 2 * (Fp - F) ≤ trE ∧
      99 / 100 * (1 / 2 : ℝ) ≤ Fp ∧ ¬ (1 / 2 * (28 / 100 * F - Q) ≤ pS) ∧
      ¬ (495 / 1000 * (1 / 2 : ℝ) ≤ trE + 10 * pS) :=
  ⟨0, 1 / 2, 1 / 2, -(2 / 5), 0, le_refl _, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- With the factor `0.99` replaced by `0.5` the final constant `1.1 κ`, `κ = 0.4 δ`, fails,
while with `0.99` it holds (for `δ = 1/2`). -/
theorem fails_with_half_factor :
    (11 / 10 : ℝ) * (4 / 10 * (1 / 2)) ≤ 99 / 100 * (494 / 1000 * (1 / 2)) ∧
    ¬ ((11 / 10 : ℝ) * (4 / 10 * (1 / 2)) ≤ 1 / 2 * (494 / 1000 * (1 / 2))) := by
  norm_num

end U12Q4
