import Mathlib
import CycF
import U12Q4_Chain

/-! # The truncation

The event `E` that `‖X‖_F² > T` or `‖X'‖_F² > T` has probability at most `2 · 2^{mn/2} e^{-π T/2}`
(Markov's inequality applied to `exp(π ‖X‖²/2)`), and the matrix `R` is replaced by `0` on `E`.
The change of `E[R]` is bounded in Frobenius norm by the Cauchy-Schwarz inequality.
-/

open Matrix Finset

namespace U12Q4

open Classical

variable {Ω : Type*} [Fintype Ω]

/-! ## Expectations: sums, products, Cauchy-Schwarz -/

lemma Wts.ex_sum {ι : Type*} (P : Wts Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    P.ex (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, P.ex (f i) := by
  unfold Wts.ex
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma ind_mul_self (A : Ω → Prop) (ω : Ω) : ind A ω * ind A ω = ind A ω := by
  unfold ind; split_ifs <;> norm_num

/-- Cauchy-Schwarz for an expectation restricted to an event. -/
theorem cs_event (P : Wts Ω) (a : Ω → ℝ) (E : Ω → Prop) :
    (P.ex fun ω => a ω * ind E ω) ^ 2 ≤ P.ex (fun ω => a ω ^ 2) * P.pr E := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun ω => Real.sqrt (P.w ω) * a ω) (fun ω => Real.sqrt (P.w ω) * ind E ω)
  have e1 : ∑ ω, (Real.sqrt (P.w ω) * a ω) * (Real.sqrt (P.w ω) * ind E ω)
      = P.ex fun ω => a ω * ind E ω := by
    unfold Wts.ex
    refine Finset.sum_congr rfl fun ω _ => ?_
    have := Real.mul_self_sqrt (P.nonneg ω)
    calc _ = (Real.sqrt (P.w ω) * Real.sqrt (P.w ω)) * (a ω * ind E ω) := by ring
      _ = _ := by rw [this]
  have e2 : ∑ ω, (Real.sqrt (P.w ω) * a ω) ^ 2 = P.ex fun ω => a ω ^ 2 := by
    unfold Wts.ex
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (P.nonneg ω)]
  have e3 : ∑ ω, (Real.sqrt (P.w ω) * ind E ω) ^ 2 = P.pr E := by
    unfold Wts.pr Wts.ex
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (P.nonneg ω), sq, ind_mul_self]
  rwa [e1, e2, e3] at h

/-! ## Matrices -/

variable {n : ℕ}

/-- Squared Frobenius norm. -/
def fnsq (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

lemma fnsq_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ fnsq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Entrywise expectation of a random matrix. -/
noncomputable def exM (P : Wts Ω) (R : Ω → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => P.ex fun ω => R ω i j

/-- Step 5 of the algorithm: replace `R` by `0` on the event `E`. -/
noncomputable def trunc (E : Ω → Prop) (R : Ω → Matrix (Fin n) (Fin n) ℝ) : Ω → Matrix (Fin n) (Fin n) ℝ :=
  fun ω => if E ω then 0 else R ω

/-- The change of `E[R]` by step 5 has squared Frobenius norm at most `E‖R‖_F² · Pr[E]`. -/
theorem fnsq_change (P : Wts Ω) (R : Ω → Matrix (Fin n) (Fin n) ℝ) (E : Ω → Prop) :
    fnsq (exM P R - exM P (trunc E R)) ≤ P.ex (fun ω => fnsq (R ω)) * P.pr E := by
  have hent : ∀ i j, (exM P R - exM P (trunc E R)) i j = P.ex fun ω => R ω i j * ind E ω := by
    intro i j
    simp only [exM, Matrix.sub_apply, Matrix.of_apply]
    rw [← P.ex_sub]
    congr 1; funext ω
    by_cases h : E ω <;> simp [trunc, ind, h]
  have : fnsq (exM P R - exM P (trunc E R)) ≤
      ∑ i, ∑ j, P.ex (fun ω => R ω i j ^ 2) * P.pr E := by
    unfold fnsq
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [hent]; exact cs_event P _ E
  refine this.trans (le_of_eq ?_)
  simp_rw [← Finset.sum_mul]
  congr 1
  unfold fnsq
  rw [P.ex_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.ex_sum]

/-- `(tr A)² ≤ n ‖A‖_F²`. -/
theorem trace_sq_le (A : Matrix (Fin n) (Fin n) ℝ) : (trace A) ^ 2 ≤ n * fnsq A := by
  have h1 : (∑ i, A i i) ^ 2 ≤ n * ∑ i, A i i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => A i i)
    simpa using this
  have h2 : ∑ i, A i i ^ 2 ≤ fnsq A := by
    unfold fnsq
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (f := fun j => A i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 : (trace A) ^ 2 ≤ n * ∑ i, A i i ^ 2 := by simpa [trace, Matrix.diag] using h1
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))

/-- `‖Aᵀ w‖² ≤ ‖A‖_F² ‖w‖²`. -/
theorem nsq_vecMul_le (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    CycF.nsq (w ᵥ* A) ≤ fnsq A * CycF.nsq w := by
  have e : fnsq A = ∑ j, ∑ i, A i j ^ 2 := by unfold fnsq; exact Finset.sum_comm
  rw [e]
  unfold CycF.nsq dotProduct vecMul
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun i => w i) (fun i => A i j)
  simp only [dotProduct, sq] at h ⊢
  calc (∑ i, w i * A i j) * (∑ i, w i * A i j) ≤ (∑ i, w i * w i) * ∑ i, A i j * A i j := h
    _ = _ := by ring

end U12Q4
