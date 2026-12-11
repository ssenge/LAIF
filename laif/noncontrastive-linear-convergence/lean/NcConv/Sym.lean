import NcConv.DLaw

/-!
# Whitened inputs: the predictor becomes symmetric

Stop-gradient flow (`C = A`) with `Σ = ρ I` and a symmetric `Σyx = S`. With `K = B - Bᵀ` and `P = A Aᵀ`:

* `skew_field`: `K' = -λ K - ρ (B P - P Bᵀ)`.
* `frob_cs`: Cauchy-Schwarz for the trace inner product `⟨X, Y⟩ = tr(Xᵀ Y)`.
* `pair_nonneg`: on the balanced set `P = Bᵀ B`, `⟨K, B P - P Bᵀ⟩ ≥ 0`; `pair_pos_example` shows it can be positive.
* `sym_decay`: if `Bᵀ B = A Aᵀ` at time 0 and `ρ ≥ 0`, then `‖K(t)‖² ≤ e^{-2 λ t} ‖K(0)‖²` for `t ≥ 0`
  (Frobenius norm).
* `sym_decay_nonvacuous`: a solution with balanced start and `K(0) ≠ 0` exists.
-/

set_option linter.unusedSectionVars false

open Matrix

namespace NcConv

open SelfPred

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- The skew part of the predictor field. -/
lemma skew_field (lam rho : ℝ) (S : Matrix m m ℝ) (hS : Sᵀ = S) (A : Matrix n m ℝ) (B : Matrix n n ℝ) :
    fieldB lam (rho • 1) S A B A - (fieldB lam (rho • 1) S A B A)ᵀ
      = -lam • (B - Bᵀ) - rho • (B * (A * Aᵀ) - A * Aᵀ * Bᵀ) := by
  simp only [fieldB, resid, transpose_neg, transpose_add, transpose_sub, transpose_mul, transpose_smul,
    transpose_transpose, hS, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.mul_assoc]
  module

lemma trace_frob (X Y : Matrix n n ℝ) : trace (Xᵀ * Y) = ∑ p : n × n, X p.1 p.2 * Y p.1 p.2 := by
  simp only [trace, diag, Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma frob_nonneg (X : Matrix n n ℝ) : 0 ≤ trace (Xᵀ * X) := by
  rw [trace_frob]; exact Finset.sum_nonneg fun p _ => mul_self_nonneg _

lemma frob_cs (X Y : Matrix n n ℝ) : trace (Xᵀ * Y) ^ 2 ≤ trace (Xᵀ * X) * trace (Yᵀ * Y) := by
  rw [trace_frob, trace_frob, trace_frob]
  simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : n × n => X p.1 p.2) (fun p => Y p.1 p.2)

/-- The pairing in closed form: `⟨K, B P - P Bᵀ⟩ = 2 (‖P‖² - ⟨P, B B⟩)` for `P = Bᵀ B`. -/
lemma pair_eq (B : Matrix n n ℝ) :
    trace ((B - Bᵀ)ᵀ * (B * (Bᵀ * B) - Bᵀ * B * Bᵀ))
      = 2 * (trace ((Bᵀ * B)ᵀ * (Bᵀ * B)) - trace ((Bᵀ * B)ᵀ * (B * B))) := by
  have h1 : trace (B * (B * (Bᵀ * B))) = trace (Bᵀ * (B * (B * B))) := by
    rw [trace_mul_comm B (B * (Bᵀ * B))]; simp only [Matrix.mul_assoc]
    rw [trace_mul_comm B (Bᵀ * (B * B))]; simp only [Matrix.mul_assoc]
  have h2 : trace (Bᵀ * (Bᵀ * (B * Bᵀ))) = trace (Bᵀ * (B * (B * B))) := by
    rw [← trace_transpose]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [trace_mul_comm B (Bᵀ * (B * B))]; simp only [Matrix.mul_assoc]
  have h3 : trace (B * (Bᵀ * (B * Bᵀ))) = trace (Bᵀ * (B * (Bᵀ * B))) := by
    rw [trace_mul_comm B (Bᵀ * (B * Bᵀ))]; simp only [Matrix.mul_assoc]
  simp only [transpose_sub, transpose_transpose, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, trace_sub,
    Matrix.mul_assoc]
  rw [h1, h2, h3]; ring

/-- **The pairing is nonnegative** on the balanced set. -/
lemma pair_nonneg (B : Matrix n n ℝ) : 0 ≤ trace ((B - Bᵀ)ᵀ * (B * (Bᵀ * B) - Bᵀ * B * Bᵀ)) := by
  rw [pair_eq]
  set P := Bᵀ * B
  have hx := frob_nonneg P
  have hy := frob_nonneg (B * B)
  -- ‖B B‖² = ⟨B Bᵀ, Bᵀ B⟩ ≤ ‖B Bᵀ‖ ‖P‖ = ‖P‖²
  have hyx : trace ((B * B)ᵀ * (B * B)) = trace ((B * Bᵀ)ᵀ * P) := by
    simp only [P, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [trace_mul_comm B (Bᵀ * (Bᵀ * B))]; simp only [Matrix.mul_assoc]
  have hqq : trace ((B * Bᵀ)ᵀ * (B * Bᵀ)) = trace (Pᵀ * P) := by
    simp only [P, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [trace_mul_comm B (Bᵀ * (B * Bᵀ))]; simp only [Matrix.mul_assoc]
  have c1 := frob_cs (B * Bᵀ) P
  rw [← hyx, hqq] at c1
  have hyle : trace ((B * B)ᵀ * (B * B)) ≤ trace (Pᵀ * P) := by nlinarith
  have c2 := frob_cs P (B * B)
  have : trace (Pᵀ * (B * B)) ≤ trace (Pᵀ * P) := by nlinarith
  linarith

lemma hasDerivAt_trace {X : ℝ → Matrix n n ℝ} {X' : Matrix n n ℝ} {t : ℝ} (h : HasMatDeriv X X' t) :
    HasDerivAt (fun s => trace (X s)) (trace X') t := by
  simp only [trace, diag]
  exact HasDerivAt.fun_sum fun i _ => h i i

/-- **Symmetry of the predictor.** For the stop-gradient flow with `Σ = ρ I` (`ρ ≥ 0`), symmetric `Σyx` and a
balanced start `Bᵀ B = A Aᵀ`, the skew part `K = B - Bᵀ` satisfies `‖K(t)‖² ≤ e^{-2 λ t} ‖K(0)‖²` for `t ≥ 0`. -/
theorem sym_decay {lam rho : ℝ} {S : Matrix m m ℝ} (hS : Sᵀ = S) (hrho : 0 ≤ rho) {A : ℝ → Matrix n m ℝ}
    {B : ℝ → Matrix n n ℝ} (h : IsSol lam (rho • 1) S A B A) (h0 : gap (A 0) (B 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    trace ((B t - (B t)ᵀ)ᵀ * (B t - (B t)ᵀ))
      ≤ Real.exp (-2 * lam * t) * trace ((B 0 - (B 0)ᵀ)ᵀ * (B 0 - (B 0)ᵀ)) := by
  set f : ℝ → ℝ := fun s => trace ((B s - (B s)ᵀ)ᵀ * (B s - (B s)ᵀ))
  have hbal : ∀ s, A s * (A s)ᵀ = (B s)ᵀ * B s := fun s => by
    have := gap_law h s; rw [h0, smul_zero, gap, sub_eq_zero] at this; exact this.symm
  have hf : ∀ s, HasDerivAt f (-2 * lam * f s - 2 * rho *
      trace ((B s - (B s)ᵀ)ᵀ * (B s * ((B s)ᵀ * B s) - (B s)ᵀ * B s * (B s)ᵀ))) s := by
    intro s
    obtain ⟨_, hB⟩ := h s
    have hK := hmd_sub hB hB.transpose
    have hd := hasDerivAt_trace (hK.transpose.mul hK)
    refine hd.congr_deriv ?_
    rw [skew_field lam rho S hS, hbal s, trace_add, ← trace_transpose (_ᵀ * _)]
    simp only [f, transpose_mul, transpose_transpose, transpose_sub, transpose_smul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul, Matrix.mul_assoc,
      trace_neg, Matrix.mul_neg, neg_smul]
    ring
  set g : ℝ → ℝ := fun s => Real.exp (2 * lam * s) * f s
  have hg : ∀ s, HasDerivAt g (Real.exp (2 * lam * s) * (-2 * rho *
      trace ((B s - (B s)ᵀ)ᵀ * (B s * ((B s)ᵀ * B s) - (B s)ᵀ * B s * (B s)ᵀ)))) s := by
    intro s
    have he : HasDerivAt (fun s => Real.exp (2 * lam * s)) (Real.exp (2 * lam * s) * (2 * lam)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * lam)).exp
    exact (he.fun_mul (hf s)).congr_deriv (by ring)
  have anti : Antitone g := antitone_of_deriv_nonpos (fun s => (hg s).differentiableAt) fun s => by
    rw [(hg s).deriv]
    have := pair_nonneg (B s)
    have := Real.exp_pos (2 * lam * s)
    have : 0 ≤ rho * trace ((B s - (B s)ᵀ)ᵀ * (B s * ((B s)ᵀ * B s) - (B s)ᵀ * B s * (B s)ᵀ)) :=
      mul_nonneg hrho (pair_nonneg (B s))
    nlinarith
  have := anti ht
  simp only [g, mul_zero, Real.exp_zero, one_mul] at this
  have he := Real.exp_pos (2 * lam * t)
  rw [show Real.exp (-2 * lam * t) = (Real.exp (2 * lam * t))⁻¹ by rw [← Real.exp_neg]; ring_nf]
  rw [le_inv_mul_iff₀ he]
  exact this

/-- The pairing of `pair_nonneg` can be positive: for `B = [[1, 1], [0, 1]]` it equals 4. -/
lemma pair_pos_example :
    trace ((!![1, 1; 0, 1] - (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)ᵀ *
      (!![1, 1; 0, 1] * ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 1; 0, 1])
        - (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 1; 0, 1] * (!![1, 1; 0, 1])ᵀ)) = 4 := by
  simp [trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct]
  norm_num

/-- `sym_decay` has content: with `ρ = 0`, `S = 0`, `λ = 1`, the curves `A(t) = e^{-t} I`, `B(t) = e^{-t} J` with the
rotation `J = [[0, -1], [1, 0]]` solve the flow, start balanced (`Jᵀ J = I`), and have `K(0) = J - Jᵀ ≠ 0`. -/
theorem sym_decay_nonvacuous :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsSol 1 ((0 : ℝ) • 1) 0 A B A ∧ gap (A 0) (B 0) = 0 ∧ B 0 - (B 0)ᵀ ≠ 0 := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  have he : ∀ t, HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := fun t => by
    simpa using (hasDerivAt_neg t).exp
  refine ⟨fun t => Real.exp (-t) • 1, fun t => Real.exp (-t) • J, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (hmd_smul (he t) (hasMatDeriv_const _ t)).congr_deriv ?_
    simp [fieldA, resid]
  · refine (hmd_smul (he t) (hasMatDeriv_const _ t)).congr_deriv ?_
    simp [fieldB, resid]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gap, J, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hK
    have := congrFun (congrFun hK 1) 0
    simp [J] at this

end NcConv
