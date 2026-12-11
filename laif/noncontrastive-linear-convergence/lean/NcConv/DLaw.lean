import SelfPred.Flow

/-!
# Linear non-contrastive flows: the exact law of the balance gap

The linear stop-gradient and moving-average flows of a two-layer non-contrastive model: encoder `A : Matrix n m ℝ`,
predictor `B : Matrix n n ℝ`, target `C : Matrix n m ℝ`, input covariance `Σ`, cross-covariance `Σyx` and weight
decay `λ`:

  `A' = -(Bᵀ R + λ A)`, `B' = -(R Aᵀ + λ B)`, `R = B A Σ - C Σyx`.

The target `C` is arbitrary (stop-gradient: `C = A`; moving average: `C' = κ (A - C)`).

* `gap_field`: for every `R`, the derivative of `D = Bᵀ B - A Aᵀ` along the flow is `-2 λ D`.
* `gap_law`: along every solution, `D(t) = exp(-2 λ t) D(0)` for all `t`.
* `gap_law_nonvacuous`: a solution with `D(0) ≠ 0` exists.
-/

set_option linter.unusedSectionVars false

open Matrix

namespace NcConv

open SelfPred

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The residual `R = B A Σ - C Σyx`. -/
def resid (Sig Syx : Matrix m m ℝ) (A : Matrix n m ℝ) (B : Matrix n n ℝ) (C : Matrix n m ℝ) : Matrix n m ℝ :=
  B * A * Sig - C * Syx

/-- The encoder field `-(Bᵀ R + λ A)`. -/
def fieldA (lam : ℝ) (Sig Syx : Matrix m m ℝ) (A : Matrix n m ℝ) (B : Matrix n n ℝ) (C : Matrix n m ℝ) :
    Matrix n m ℝ :=
  -(Bᵀ * resid Sig Syx A B C + lam • A)

/-- The predictor field `-(R Aᵀ + λ B)`. -/
def fieldB (lam : ℝ) (Sig Syx : Matrix m m ℝ) (A : Matrix n m ℝ) (B : Matrix n n ℝ) (C : Matrix n m ℝ) :
    Matrix n n ℝ :=
  -(resid Sig Syx A B C * Aᵀ + lam • B)

/-- The balance gap `D = Bᵀ B - A Aᵀ`. -/
def gap (A : Matrix n m ℝ) (B : Matrix n n ℝ) : Matrix n n ℝ := Bᵀ * B - A * Aᵀ

/-- The derivative of the gap along the field is `-2 λ D`, whatever the residual `R`. -/
lemma gap_field (lam : ℝ) (A : Matrix n m ℝ) (B : Matrix n n ℝ) (R : Matrix n m ℝ) :
    (-(R * Aᵀ + lam • B))ᵀ * B + Bᵀ * (-(R * Aᵀ + lam • B))
      - ((-(Bᵀ * R + lam • A)) * Aᵀ + A * (-(Bᵀ * R + lam • A))ᵀ) = (-2 * lam) • gap A B := by
  simp only [gap, transpose_neg, transpose_add, transpose_mul, transpose_smul, transpose_transpose,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc]
  module

lemma hmd_add {m l : Type*} [Fintype m] [Fintype l] {X Y : ℝ → Matrix m l ℝ}
    {X' Y' : Matrix m l ℝ} {t : ℝ} (hX : HasMatDeriv X X' t) (hY : HasMatDeriv Y Y' t) :
    HasMatDeriv (fun s => X s + Y s) (X' + Y') t := fun i j => by
  simpa using (hX i j).fun_add (hY i j)

lemma hmd_sub {m l : Type*} [Fintype m] [Fintype l] {X Y : ℝ → Matrix m l ℝ}
    {X' Y' : Matrix m l ℝ} {t : ℝ} (hX : HasMatDeriv X X' t) (hY : HasMatDeriv Y Y' t) :
    HasMatDeriv (fun s => X s - Y s) (X' - Y') t := fun i j => by
  simpa using (hX i j).fun_sub (hY i j)

lemma hmd_smul {m l : Type*} [Fintype m] [Fintype l] {c : ℝ → ℝ} {c' : ℝ}
    {X : ℝ → Matrix m l ℝ} {X' : Matrix m l ℝ} {t : ℝ} (hc : HasDerivAt c c' t) (hX : HasMatDeriv X X' t) :
    HasMatDeriv (fun s => c s • X s) (c' • X t + c t • X') t := fun i j => by
  have h := hc.fun_smul (hX i j)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
  convert h using 1; ring

/-- A solution of the flow, for a given target trajectory `C`. -/
def IsSol (lam : ℝ) (Sig Syx : Matrix m m ℝ) (A : ℝ → Matrix n m ℝ) (B : ℝ → Matrix n n ℝ)
    (C : ℝ → Matrix n m ℝ) : Prop :=
  ∀ t, HasMatDeriv A (fieldA lam Sig Syx (A t) (B t) (C t)) t ∧
    HasMatDeriv B (fieldB lam Sig Syx (A t) (B t) (C t)) t

lemma hasMatDeriv_gap {lam : ℝ} {Sig Syx : Matrix m m ℝ} {A : ℝ → Matrix n m ℝ} {B : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix n m ℝ} (h : IsSol lam Sig Syx A B C) (t : ℝ) :
    HasMatDeriv (fun s => gap (A s) (B s)) ((-2 * lam) • gap (A t) (B t)) t := by
  obtain ⟨hA, hB⟩ := h t
  have hd := hmd_sub (hB.transpose.mul hB) (hA.mul hA.transpose)
  refine hd.congr_deriv ?_
  rw [← gap_field lam (A t) (B t) (resid Sig Syx (A t) (B t) (C t))]
  simp only [fieldA, fieldB]

/-- **Gap law.** Along every solution, `Bᵀ B - A Aᵀ = exp(-2 λ t) (Bᵀ B - A Aᵀ)(0)`, for the stop-gradient and the
moving-average flow alike (the target trajectory `C` is arbitrary). -/
theorem gap_law {lam : ℝ} {Sig Syx : Matrix m m ℝ} {A : ℝ → Matrix n m ℝ} {B : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix n m ℝ} (h : IsSol lam Sig Syx A B C) (t : ℝ) :
    gap (A t) (B t) = Real.exp (-2 * lam * t) • gap (A 0) (B 0) := by
  have hX : ∀ s, HasMatDeriv (fun s => Real.exp (2 * lam * s) • gap (A s) (B s)) 0 s := by
    intro s
    have he : HasDerivAt (fun s => Real.exp (2 * lam * s)) (Real.exp (2 * lam * s) * (2 * lam)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * lam)).exp
    refine (hmd_smul he (hasMatDeriv_gap h s)).congr_deriv ?_
    rw [smul_smul, ← add_smul]; simp
  have hc := eq_of_hasMatDeriv_zero hX t 0
  simp only [mul_zero, Real.exp_zero, one_smul] at hc
  rw [← hc, smul_smul, ← Real.exp_add]
  simp

/-- The gap law has content: with `Σ = Σyx = 0`, `λ = 1`, `A(t) = 0` and `B(t) = e^{-t} I` solve the flow, and
their gap `e^{-2t} I` is not zero. -/
theorem gap_law_nonvacuous :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 1) ℝ) (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsSol 1 0 0 A B A ∧ gap (A 0) (B 0) ≠ 0 := by
  refine ⟨fun _ => 0, fun t => Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ), fun t => ⟨?_, ?_⟩, ?_⟩
  · simpa [fieldA, resid] using hasMatDeriv_const (0 : Matrix (Fin 2) (Fin 1) ℝ) t
  · have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    refine (hmd_smul he (hasMatDeriv_const (1 : Matrix (Fin 2) (Fin 2) ℝ) t)).congr_deriv ?_
    simp [fieldB, resid]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [gap] at this

end NcConv
