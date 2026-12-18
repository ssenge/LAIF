import Mathlib
import CycF
import U12Q4_Chain
import U12Q4_Trunc
import U12Q4_Tail

/-! # The truncation bound, explicit threshold, and the final constants -/

open Matrix Finset

namespace U12Q4

open Classical

variable {Ω : Type*} [Fintype Ω]

/-- The probability bound `ρ₀ = 10^{-8} δ² / (C₀ (Υ+1)² m² n⁶)` that makes the truncation change
`E[R]` by at most `10^{-4} δ / n²` in Frobenius norm. -/
noncomputable def rho0 (n m : ℕ) (δ Υ C0 : ℝ) : ℝ :=
  (1 / 10 ^ 8) * δ ^ 2 / (C0 * (Υ + 1) ^ 2 * ((m : ℝ) ^ 2 * (n : ℝ) ^ 6))

/-- The explicit threshold `T₀ = m n + ln(1/ρ₀)`: any `T ≥ T₀` works in the truncation. -/
noncomputable def Tthr (n m : ℕ) (δ Υ C0 : ℝ) : ℝ :=
  ((m * n : ℕ) : ℝ) + Real.log (1 / rho0 n m δ Υ C0)

lemma rho0_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {δ Υ C0 : ℝ} (hδ : 0 < δ) (hΥ : 0 ≤ Υ)
    (hC : 1 ≤ C0) : 0 < rho0 n m δ Υ C0 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < m := by exact_mod_cast hm
  unfold rho0; positivity

lemma rho0_le_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {δ Υ C0 : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hΥ : 0 ≤ Υ) (hC : 1 ≤ C0) : rho0 n m δ Υ C0 ≤ 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold rho0
  rw [div_le_one (by positivity)]
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn'
  have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm'
  have h3 : (1 : ℝ) ≤ (Υ + 1) ^ 2 := one_le_pow₀ (by linarith)
  have h4 : (1 : ℝ) ≤ C0 * (Υ + 1) ^ 2 * ((m : ℝ) ^ 2 * (n : ℝ) ^ 6) := by
    have := mul_le_mul h2 h1 zero_le_one (by linarith)
    have h5 := mul_le_mul hC h3 zero_le_one (by linarith)
    nlinarith
  have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  nlinarith

/-- **The truncation.**  If `E[‖R‖_F²] ≤ C₀ (Υ+1)² (m n)²`, the two Gaussian samples have the
tail bound of Fact 2.3(c), and `T ≥ m n + ln(1/ρ₀)`, then replacing `R` by `0` on
`E = (‖X‖_F² > T or ‖X'‖_F² > T)` changes `E[R]` by a matrix of Frobenius norm at most
`10^{-4} δ / n²`. -/
theorem truncation_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {δ Υ C0 T : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hΥ : 0 ≤ Υ) (hC0 : 1 ≤ C0) (P : Wts Ω)
    (R : Ω → Matrix (Fin n) (Fin n) ℝ) (f f' : Ω → ℝ)
    (hR : P.ex (fun ω => fnsq (R ω)) ≤ C0 * (Υ + 1) ^ 2 * ((m : ℝ) * n) ^ 2)
    (hf : Fact23cHyp P f (m * n)) (hf' : Fact23cHyp P f' (m * n))
    (hT : Tthr n m δ Υ C0 ≤ T) :
    fnsq (exM P R - exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) ≤
      (1 / 10 ^ 4 * δ / (n : ℝ) ^ 2) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hρ := rho0_pos hn1 hm hδ0 hΥ hC0
  have hρ1 := rho0_le_one hn1 hm hδ0 hδ1 hΥ hC0
  have hd : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hprE := prE_le P f f' (m * n) T hf hf'
  have htail := tail_numeric hρ hρ1 hd hT
  have hpr : P.pr (fun ω => T < f ω ∨ T < f' ω) ≤ rho0 n m δ Υ C0 := hprE.trans htail
  have h1 := fnsq_change P R (fun ω => T < f ω ∨ T < f' ω)
  have hB : 0 ≤ P.ex (fun ω => fnsq (R ω)) := P.ex_nonneg fun ω => fnsq_nonneg _
  have h2 : P.ex (fun ω => fnsq (R ω)) * P.pr (fun ω => T < f ω ∨ T < f' ω) ≤
      C0 * (Υ + 1) ^ 2 * ((m : ℝ) * n) ^ 2 * rho0 n m δ Υ C0 :=
    mul_le_mul hR hpr (P.pr_nonneg _) (by positivity)
  have e : C0 * (Υ + 1) ^ 2 * ((m : ℝ) * n) ^ 2 * rho0 n m δ Υ C0
      = (1 / 10 ^ 4 * δ / (n : ℝ) ^ 2) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) < C0 := by linarith
    unfold rho0
    field_simp
  linarith

/-- The trace of `E[R]` changes by at most `10^{-4} δ`. -/
theorem truncation_trace {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {δ Υ C0 T : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hΥ : 0 ≤ Υ) (hC0 : 1 ≤ C0) (P : Wts Ω)
    (R : Ω → Matrix (Fin n) (Fin n) ℝ) (f f' : Ω → ℝ)
    (hR : P.ex (fun ω => fnsq (R ω)) ≤ C0 * (Υ + 1) ^ 2 * ((m : ℝ) * n) ^ 2)
    (hf : Fact23cHyp P f (m * n)) (hf' : Fact23cHyp P f' (m * n))
    (hT : Tthr n m δ Υ C0 ≤ T) :
    trace (exM P R) - 1 / 10 ^ 4 * δ ≤
      trace (exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) := by
  have hF := truncation_bound hn hm hδ0 hδ1 hΥ hC0 P R f f' hR hf hf' hT
  set Δ := exM P R - exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R) with hΔ
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := trace_sq_le Δ
  have h2 : (n : ℝ) * fnsq Δ ≤ (1 / 10 ^ 4 * δ) ^ 2 := by
    calc (n : ℝ) * fnsq Δ ≤ n * (1 / 10 ^ 4 * δ / (n : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = (1 / 10 ^ 4 * δ) ^ 2 / (n : ℝ) ^ 3 := by field_simp
      _ ≤ (1 / 10 ^ 4 * δ) ^ 2 := by
          apply div_le_self (by positivity)
          nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : (1:ℝ) ≤ n) 3]
  have h3 : |trace Δ| ≤ 1 / 10 ^ 4 * δ := by
    apply abs_le_of_sq_le_sq' (h1.trans h2) (by positivity) |>.elim
    intro a b; exact abs_le.2 ⟨a, b⟩
  have h4 : trace Δ = trace (exM P R) - trace (exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) := by
    rw [hΔ, trace_sub]
  have := (abs_le.1 h3).2
  linarith

/-- The change of `E[R]ᵀ w`: `‖E[R']ᵀ w‖ ≤ ‖E[R]ᵀ w‖ + (10^{-4} δ / n²) ‖w‖`. -/
theorem truncation_orth {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {δ Υ C0 T : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hΥ : 0 ≤ Υ) (hC0 : 1 ≤ C0) (P : Wts Ω)
    (R : Ω → Matrix (Fin n) (Fin n) ℝ) (f f' : Ω → ℝ)
    (hR : P.ex (fun ω => fnsq (R ω)) ≤ C0 * (Υ + 1) ^ 2 * ((m : ℝ) * n) ^ 2)
    (hf : Fact23cHyp P f (m * n)) (hf' : Fact23cHyp P f' (m * n))
    (hT : Tthr n m δ Υ C0 ≤ T) (w : Fin n → ℝ) :
    CycF.nrm (w ᵥ* exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)) ≤
      CycF.nrm (w ᵥ* exM P R) + 1 / 10 ^ 4 * δ / (n : ℝ) ^ 2 * CycF.nrm w := by
  have hF := truncation_bound hn hm hδ0 hδ1 hΥ hC0 P R f f' hR hf hf' hT
  set A' := exM P (trunc (fun ω => T < f ω ∨ T < f' ω) R)
  set Δ := exM P R - A' with hΔ
  have hA' : w ᵥ* A' = w ᵥ* exM P R + -(w ᵥ* Δ) := by
    rw [hΔ, vecMul_sub]; abel
  have hneg : CycF.nrm (-(w ᵥ* Δ)) = CycF.nrm (w ᵥ* Δ) := by
    unfold CycF.nrm CycF.nsq; simp
  have hb : CycF.nrm (w ᵥ* Δ) ≤ 1 / 10 ^ 4 * δ / (n : ℝ) ^ 2 * CycF.nrm w := by
    unfold CycF.nrm
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 4 * δ / (n : ℝ) ^ 2),
      ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    exact (nsq_vecMul_le Δ w).trans (mul_le_mul_of_nonneg_right hF (CycF.nsq_nonneg w))
  rw [hA']
  calc _ ≤ CycF.nrm (w ᵥ* exM P R) + CycF.nrm (-(w ᵥ* Δ)) := CycF.nrm_add_le _ _
    _ ≤ _ := by rw [hneg]; linarith

end U12Q4
