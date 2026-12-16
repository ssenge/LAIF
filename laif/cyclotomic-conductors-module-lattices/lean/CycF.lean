import Mathlib
/-! Module-SIS reduction: Theorem 21 and Lemmas 22-25

--
-- Statements:
--   `lemma23`      Lemma 23: `Dil_a = 1 + H_a` commutes with `ζ`; `‖y‖² ≤ ‖Dil_a y‖² ≤ 4‖y‖²`;
--                  `tr(P H_a) = ‖Pa‖²/‖a‖²`; determinant of the compression to an invariant subspace
--                  `≥ 1 + ‖Pa‖²/‖a‖²`; `‖Dil_a w‖² ≤ (1+3θ²)‖w‖²` on an invariant set.  (`lemma23_nonvacuous`)
--   `lemma24`      Lemma 24 (a), (b), (c) for `y = p(ζ_c)`, `n‖y‖² = sigmaSq c p`.   (`lemma24_hyp_nonvacuous`,
--                  `traceFormula_four`)
--   `lemma22`      Lemma 22(a) (counting form, probability bound) and (b) (isomorphism), over a finite free module;
--                  `isCoprime_det_iff`: "determinant prime to q" iff the columns span `(ℤ/q)^ι`. (`lemma22_nonvacuous`)
--   `lemma25`      Lemma 25 (algebraic content): `S` with `SᵀS = G ⊗ I₄` exists (four squares), and for any such `S`,
--                  `S(ζ⊗I₄)S⁻¹` is rational, orthogonal, intertwined with `ζ⊗I₄` and annihilated by `p` if `ζ` is.
--                  (non-vacuity: the `c = 3` example `det G = 3/4` after `lemma25`)
--   `thm21b`       Theorem 21(b) arithmetic (`β'`).  (`thm21b_nonvacuous`)
--   `thm21c`       Theorem 21(c): projection to the first copy and constants (`C ≥ 6C'`, `ε ≤ ε'`, `4C`).
--                  (`thm21c_numbers_nonvacuous`, `cover_project_nonvacuous`)
-- NOT formalized: running times, success probabilities, the algorithms of [7] and [8], the second property of
-- Theorem 21(a) (approximation of the filtration by minima), and the identification `q^{-1}M/M ≅ M/qM`.
-/
open Matrix Finset Polynomial
open scoped Kronecker
namespace CycF
variable {N : ℕ}
def nsq (y : Fin N → ℝ) : ℝ := y ⬝ᵥ y
noncomputable def Hmat (c : ℕ) (ζ : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / ((c:ℝ) * nsq a)) • ∑ j ∈ range c, vecMulVec (ζ ^ j *ᵥ a) (ζ ^ j *ᵥ a)
noncomputable def Dil (c : ℕ) (ζ : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + Hmat c ζ a

lemma nsq_nonneg (y : Fin N → ℝ) : 0 ≤ nsq y := by
  unfold nsq dotProduct; exact Fintype.sum_nonneg fun i => mul_self_nonneg _
lemma nsq_pos {y : Fin N → ℝ} (h : y ≠ 0) : 0 < nsq y :=
  lt_of_le_of_ne (nsq_nonneg y) (fun h0 => h (dotProduct_self_eq_zero.mp h0.symm))
lemma mulVec_dot' (A : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec]
lemma orth_mulVec_nsq {ζ : Matrix (Fin N) (Fin N) ℝ} (h : ζᵀ * ζ = 1) (y : Fin N → ℝ) :
    nsq (ζ *ᵥ y) = nsq y := by
  unfold nsq
  rw [mulVec_dot', mulVec_mulVec, h, one_mulVec]
lemma orth_pow_nsq {ζ : Matrix (Fin N) (Fin N) ℝ} (h : ζᵀ * ζ = 1) (j : ℕ) (y : Fin N → ℝ) :
    nsq (ζ ^ j *ᵥ y) = nsq y := by
  induction j generalizing y with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, ih, orth_mulVec_nsq h]
lemma Hmat_mulVec (c : ℕ) (ζ : Matrix (Fin N) (Fin N) ℝ) (a y : Fin N → ℝ) :
    Hmat c ζ a *ᵥ y = (1 / ((c:ℝ) * nsq a)) • ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ y) • (ζ ^ j *ᵥ a) := by
  unfold Hmat
  rw [smul_mulVec, sum_mulVec]
  simp [vecMulVec_mulVec]
lemma quad_H (c : ℕ) (ζ : Matrix (Fin N) (Fin N) ℝ) (a y : Fin N → ℝ) :
    y ⬝ᵥ (Hmat c ζ a *ᵥ y) = (1 / ((c:ℝ) * nsq a)) * ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ y) ^ 2 := by
  rw [Hmat_mulVec, dotProduct_smul, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [dotProduct_comm y]; ring
lemma cs_dot (u y : Fin N → ℝ) : (u ⬝ᵥ y) ^ 2 ≤ nsq u * nsq y := by
  unfold nsq dotProduct
  have := Finset.sum_mul_sq_le_sq_mul_sq univ u y
  simpa [sq] using this
section
variable {c : ℕ} {ζ : Matrix (Fin N) (Fin N) ℝ} {a : Fin N → ℝ}
lemma kappa_c (hc : 0 < c) (ha : a ≠ 0) : (1 / ((c:ℝ) * nsq a)) * (c * nsq a) = 1 := by
  have := nsq_pos ha
  field_simp
lemma quad_le (hζ : ζᵀ * ζ = 1) (hc : 0 < c) (ha : a ≠ 0) (y : Fin N → ℝ) :
    y ⬝ᵥ (Hmat c ζ a *ᵥ y) ≤ nsq y := by
  rw [quad_H]
  have hk : 0 ≤ 1 / ((c:ℝ) * nsq a) := by have := nsq_pos ha; positivity
  have : ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ y) ^ 2 ≤ ∑ j ∈ range c, nsq a * nsq y := by
    refine sum_le_sum fun j _ => ?_
    have := cs_dot (ζ ^ j *ᵥ a) y
    rwa [orth_pow_nsq hζ] at this
  calc _ ≤ (1 / ((c:ℝ) * nsq a)) * ∑ j ∈ range c, nsq a * nsq y := by gcongr
    _ = nsq y := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have := kappa_c hc ha
      calc _ = ((1 / ((c:ℝ) * nsq a)) * (c * nsq a)) * nsq y := by ring
        _ = _ := by rw [this, one_mul]
lemma quad_nonneg (hc : 0 < c) (ha : a ≠ 0) (y : Fin N → ℝ) : 0 ≤ y ⬝ᵥ (Hmat c ζ a *ᵥ y) := by
  rw [quad_H]
  have := nsq_pos ha
  positivity
/-- `‖H y‖² ≤ ⟨y, H y⟩`. -/
lemma nsq_H_le (hζ : ζᵀ * ζ = 1) (hc : 0 < c) (ha : a ≠ 0) (y : Fin N → ℝ) :
    nsq (Hmat c ζ a *ᵥ y) ≤ y ⬝ᵥ (Hmat c ζ a *ᵥ y) := by
  set u := Hmat c ζ a *ᵥ y with hu
  set κ := 1 / ((c:ℝ) * nsq a) with hκ
  have hk : 0 ≤ κ := by have := nsq_pos ha; positivity
  have h1 : nsq u = κ * ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ y) * ((ζ ^ j *ᵥ a) ⬝ᵥ u) := by
    have e : u = κ • ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ y) • (ζ ^ j *ᵥ a) := Hmat_mulVec c ζ a y
    unfold nsq
    calc u ⬝ᵥ u = (κ • ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ y) • (ζ ^ j *ᵥ a)) ⬝ᵥ u := by rw [← e]
      _ = _ := by simp only [smul_dotProduct, sum_dotProduct, smul_eq_mul]
  have hA : y ⬝ᵥ (Hmat c ζ a *ᵥ y) = κ * ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ y) ^ 2 := quad_H c ζ a y
  have hB : u ⬝ᵥ (Hmat c ζ a *ᵥ u) = κ * ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ u) ^ 2 := quad_H c ζ a u
  have hBle : κ * ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ u) ^ 2 ≤ nsq u := by
    rw [← hB]; exact quad_le hζ hc ha u
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range c) (fun j => ((ζ ^ j *ᵥ a) ⬝ᵥ y)) (fun j => ((ζ ^ j *ᵥ a) ⬝ᵥ u))
  have key : (nsq u) ^ 2 ≤ (y ⬝ᵥ (Hmat c ζ a *ᵥ y)) * nsq u := by
    have e : (nsq u) ^ 2 = (κ * ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ y) * ((ζ ^ j *ᵥ a) ⬝ᵥ u)) ^ 2 := by rw [← h1]
    rw [e, mul_pow]
    calc κ ^ 2 * (∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ y) * ((ζ ^ j *ᵥ a) ⬝ᵥ u)) ^ 2
        ≤ κ ^ 2 * ((∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ y) ^ 2) * ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ u) ^ 2) := by gcongr
      _ = (κ * ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ y) ^ 2) * (κ * ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ u) ^ 2) := by ring
      _ ≤ (κ * ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ y) ^ 2) * nsq u := by
        gcongr
      _ = _ := by rw [hA]
  rcases (nsq_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]; exact quad_nonneg hc ha y
  · nlinarith


lemma Hmat_comm (hζ : ζᵀ * ζ = 1) (hpow : ζ ^ c = 1) (hc : 0 < c) :
    ζ * Hmat c ζ a = Hmat c ζ a * ζ := by
  have key : ζ * Hmat c ζ a * ζᵀ = Hmat c ζ a := by
    unfold Hmat
    rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    have e : ∀ j, ζ * vecMulVec (ζ ^ j *ᵥ a) (ζ ^ j *ᵥ a) * ζᵀ
        = vecMulVec (ζ ^ (j+1) *ᵥ a) (ζ ^ (j+1) *ᵥ a) := by
      intro j
      rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, pow_succ', ← mulVec_mulVec]
    simp_rw [e]
    have h0 := Finset.sum_range_succ (fun j => vecMulVec (ζ ^ j *ᵥ a) (ζ ^ j *ᵥ a)) c
    have h1 := Finset.sum_range_succ' (fun j => vecMulVec (ζ ^ j *ᵥ a) (ζ ^ j *ᵥ a)) c
    rw [hpow] at h0
    simp only [pow_zero] at h0 h1
    have := h0.symm.trans h1
    simpa using this.symm
  have hζ' : ζ * ζᵀ = 1 := mul_eq_one_comm.mp hζ
  calc ζ * Hmat c ζ a = ζ * Hmat c ζ a * (ζᵀ * ζ) := by rw [hζ, mul_one]
    _ = (ζ * Hmat c ζ a * ζᵀ) * ζ := by rw [Matrix.mul_assoc _ ζᵀ ζ]
    _ = _ := by rw [key]


lemma nsq_add (y u : Fin N → ℝ) : nsq (y + u) = nsq y + 2 * (y ⬝ᵥ u) + nsq u := by
  unfold nsq
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm u y]; ring

lemma Dil_mulVec (y : Fin N → ℝ) : Dil c ζ a *ᵥ y = y + Hmat c ζ a *ᵥ y := by
  unfold Dil; rw [add_mulVec, one_mulVec]

lemma Dil_nsq_eq (y : Fin N → ℝ) :
    nsq (Dil c ζ a *ᵥ y) = nsq y + 2 * (y ⬝ᵥ (Hmat c ζ a *ᵥ y)) + nsq (Hmat c ζ a *ᵥ y) := by
  rw [Dil_mulVec, nsq_add]

lemma dil_norm_bounds (hζ : ζᵀ * ζ = 1) (hc : 0 < c) (ha : a ≠ 0) (y : Fin N → ℝ) :
    nsq y ≤ nsq (Dil c ζ a *ᵥ y) ∧ nsq (Dil c ζ a *ᵥ y) ≤ 4 * nsq y := by
  rw [Dil_nsq_eq]
  have h1 := quad_nonneg (ζ := ζ) hc ha y
  have h2 := quad_le hζ hc ha y
  have h3 := nsq_H_le hζ hc ha y
  have h4 := nsq_nonneg (Hmat c ζ a *ᵥ y)
  constructor <;> linarith

lemma pow_mem_of_invariant {W : Set (Fin N → ℝ)} (hW : ∀ w ∈ W, ζ *ᵥ w ∈ W) {w : Fin N → ℝ}
    (hw : w ∈ W) (k : ℕ) : ζ ^ k *ᵥ w ∈ W := by
  induction k with
  | zero => simpa using hw
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hW _ ih

lemma transpose_pow_mul (hζ : ζᵀ * ζ = 1) (j : ℕ) : (ζ ^ j)ᵀ * ζ ^ j = 1 := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [transpose_pow, pow_succ, pow_succ' ζ k]
    rw [transpose_pow] at ih
    calc (ζᵀ ^ k * ζᵀ) * (ζ * ζ ^ k) = ζᵀ ^ k * (ζᵀ * ζ) * ζ ^ k := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hζ, mul_one, ih]

lemma transpose_pow_eq (hζ : ζᵀ * ζ = 1) (hpow : ζ ^ c = 1) {j : ℕ} (hj : j ≤ c) :
    (ζ ^ j)ᵀ = ζ ^ (c - j) := by
  have : ζ ^ j * ζ ^ (c - j) = 1 := by rw [← pow_add, Nat.add_sub_cancel' hj, hpow]
  calc (ζ ^ j)ᵀ = (ζ ^ j)ᵀ * (ζ ^ j * ζ ^ (c - j)) := by rw [this, mul_one]
    _ = ((ζ ^ j)ᵀ * ζ ^ j) * ζ ^ (c - j) := by rw [Matrix.mul_assoc]
    _ = _ := by rw [transpose_pow_mul hζ, one_mul]

/-- Dilation bound on an invariant set. -/
lemma dil_invariant_bound (hζ : ζᵀ * ζ = 1) (hpow : ζ ^ c = 1) (hc : 0 < c) (ha : a ≠ 0)
    {W : Set (Fin N → ℝ)} (hW : ∀ w ∈ W, ζ *ᵥ w ∈ W) {θ : ℝ}
    (hθ : ∀ w ∈ W, (a ⬝ᵥ w) ^ 2 ≤ θ ^ 2 * nsq a * nsq w) {w : Fin N → ℝ} (hw : w ∈ W) :
    nsq (Dil c ζ a *ᵥ w) ≤ (1 + 3 * θ ^ 2) * nsq w := by
  have hA : w ⬝ᵥ (Hmat c ζ a *ᵥ w) ≤ θ ^ 2 * nsq w := by
    rw [quad_H]
    have : ∑ j ∈ range c, ((ζ ^ j *ᵥ a) ⬝ᵥ w) ^ 2 ≤ ∑ j ∈ range c, θ ^ 2 * nsq a * nsq w := by
      refine sum_le_sum fun j hj => ?_
      have hjc : j ≤ c := (mem_range.mp hj).le
      have e : (ζ ^ j *ᵥ a) ⬝ᵥ w = a ⬝ᵥ (ζ ^ (c - j) *ᵥ w) := by
        rw [mulVec_dot', transpose_pow_eq hζ hpow hjc]
      rw [e]
      have := hθ _ (pow_mem_of_invariant hW hw (c - j))
      rwa [orth_pow_nsq hζ] at this
    have hk : 0 ≤ 1 / ((c:ℝ) * nsq a) := by have := nsq_pos ha; positivity
    calc _ ≤ (1 / ((c:ℝ) * nsq a)) * ∑ j ∈ range c, θ ^ 2 * nsq a * nsq w := by gcongr
      _ = θ ^ 2 * nsq w := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have := kappa_c hc ha
        calc _ = ((1 / ((c:ℝ) * nsq a)) * (c * nsq a)) * (θ ^ 2 * nsq w) := by ring
          _ = _ := by rw [this, one_mul]
  rw [Dil_nsq_eq]
  have h3 := nsq_H_le hζ hc ha w
  nlinarith



lemma proj_dot {P : Matrix (Fin N) (Fin N) ℝ} (hPs : Pᵀ = P) (hPi : P * P = P) (u : Fin N → ℝ) :
    (P *ᵥ u) ⬝ᵥ u = nsq (P *ᵥ u) := by
  unfold nsq
  rw [mulVec_dot' P u (P *ᵥ u), hPs, mulVec_mulVec, hPi, dotProduct_comm]

/-- trace of the compression of `H_a` to a projection commuting with `ζ`. -/
lemma trace_P_H (hζ : ζᵀ * ζ = 1) (hc : 0 < c) (ha : a ≠ 0)
    {P : Matrix (Fin N) (Fin N) ℝ} (hPs : Pᵀ = P) (hPi : P * P = P) (hPc : P * ζ = ζ * P) :
    trace (P * Hmat c ζ a) = nsq (P *ᵥ a) / nsq a := by
  unfold Hmat
  rw [mul_smul_comm, trace_smul, Finset.mul_sum, trace_sum]
  have e : ∀ j ∈ range c, trace (P * vecMulVec (ζ ^ j *ᵥ a) (ζ ^ j *ᵥ a)) = nsq (P *ᵥ a) := by
    intro j _
    have hcomm : P * ζ ^ j = ζ ^ j * P := (Commute.pow_right (show Commute P ζ from hPc) j).eq
    rw [mul_vecMulVec, trace_vecMulVec, proj_dot hPs hPi, mulVec_mulVec, hcomm, ← mulVec_mulVec,
      orth_pow_nsq hζ]
  rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul, smul_eq_mul]
  have := nsq_pos ha
  field_simp



end
lemma one_add_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h1 := hf a
    have h2 : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i _ => hf i
    nlinarith

lemma det_one_add_psd {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : 1 + trace A ≤ det (1 + A) := by
  have hH := hA.1
  have hs := hH.spectral_theorem
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have hUU : U * star U = 1 := by
    have := (hH.eigenvectorUnitary).2
    exact Matrix.mem_unitaryGroup_iff.mp this
  have hUU' : star U * U = 1 := by
    have := (hH.eigenvectorUnitary).2
    exact Matrix.mem_unitaryGroup_iff'.mp this
  have hA' : A = U * diagonal hH.eigenvalues * star U := by
    simpa [Unitary.conjStarAlgAut_apply, hU] using hs
  have h1 : 1 + A = U * (1 + diagonal hH.eigenvalues) * star U := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU, ← hA']
  have hdet : det (1 + A) = ∏ i, (1 + hH.eigenvalues i) := by
    rw [h1, det_mul, det_mul, mul_comm (det U), mul_assoc, ← det_mul, hUU, det_one, mul_one]
    rw [show (1 : Matrix ι ι ℝ) + diagonal hH.eigenvalues = diagonal (fun i => 1 + hH.eigenvalues i) by
      ext i j; by_cases h : i = j <;> simp [diagonal, h, Matrix.one_apply]]
    rw [det_diagonal]
  have htr : trace A = ∑ i, hH.eigenvalues i := by
    simpa using hH.trace_eq_sum_eigenvalues
  rw [hdet, htr]
  exact one_add_sum_le_prod _ _ (fun i => hA.eigenvalues_nonneg i)


section
variable {c : ℕ} {ζ : Matrix (Fin N) (Fin N) ℝ} {a : Fin N → ℝ}
lemma Hmat_symm : (Hmat c ζ a)ᵀ = Hmat c ζ a := by
  ext i j
  simp [Hmat, vecMulVec, Matrix.sum_apply, mul_comm]

lemma Hmat_psd (hc : 0 < c) (ha : a ≠ 0) : (Hmat c ζ a).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simpa [Matrix.IsHermitian] using Hmat_symm (c := c) (ζ := ζ) (a := a)
  · simpa using quad_nonneg (ζ := ζ) hc ha x

/-- Determinant of the compression of the dilation to an invariant subspace. -/
lemma dil_det_ge {r : ℕ} (hζ : ζᵀ * ζ = 1) (hc : 0 < c) (ha : a ≠ 0)
    (Q : Matrix (Fin N) (Fin r) ℝ) (hQ : Qᵀ * Q = 1) (hPc : (Q * Qᵀ) * ζ = ζ * (Q * Qᵀ)) :
    1 + nsq ((Q * Qᵀ) *ᵥ a) / nsq a ≤ det (Qᵀ * Dil c ζ a * Q) := by
  have hpsd : (Qᵀ * Hmat c ζ a * Q).PosSemidef := by
    simpa using (Hmat_psd (ζ := ζ) hc ha).conjTranspose_mul_mul_same Q
  have h1 : Qᵀ * Dil c ζ a * Q = 1 + Qᵀ * Hmat c ζ a * Q := by
    unfold Dil
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQ]
  have h2 : trace (Qᵀ * Hmat c ζ a * Q) = nsq ((Q * Qᵀ) *ᵥ a) / nsq a := by
    rw [← trace_P_H hζ hc ha (P := Q * Qᵀ) ?_ ?_ hPc]
    · rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
    · simp [Matrix.transpose_mul]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]
  rw [h1, ← h2]
  exact det_one_add_psd hpsd
end

/-- matrix of `h ↦ h * g` on `ℚ^4` (quaternion coordinates `(1,i,j,k)`), `g = (a,b,c,d)`. -/
def quatR (g : Fin 4 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![g 0, -g 1, -g 2, -g 3;
     g 1,  g 0,  g 3, -g 2;
     g 2, -g 3,  g 0,  g 1;
     g 3,  g 2, -g 1,  g 0]

lemma quatR_mul (g : Fin 4 → ℚ) : (quatR g)ᵀ * quatR g = (∑ i, g i ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatR, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> ring

/-- `quatR g` is right multiplication by the quaternion `g`. -/
lemma quatR_mulVec (g : Fin 4 → ℚ) (h : Fin 4 → ℚ) :
    quatR g *ᵥ h = ![(( ⟨h 0, h 1, h 2, h 3⟩ : Quaternion ℚ) * ⟨g 0, g 1, g 2, g 3⟩).re,
                    ((⟨h 0, h 1, h 2, h 3⟩ : Quaternion ℚ) * ⟨g 0, g 1, g 2, g 3⟩).imI,
                    ((⟨h 0, h 1, h 2, h 3⟩ : Quaternion ℚ) * ⟨g 0, g 1, g 2, g 3⟩).imJ,
                    ((⟨h 0, h 1, h 2, h 3⟩ : Quaternion ℚ) * ⟨g 0, g 1, g 2, g 3⟩).imK] := by
  ext i
  fin_cases i <;> simp [quatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- every nonnegative rational is a sum of four squares of rationals (Lagrange). -/
lemma ratFourSquares (d : ℚ) (hd : 0 ≤ d) : ∃ x : Fin 4 → ℚ, ∑ i, x i ^ 2 = d := by
  obtain ⟨a, b, c, e, h⟩ := Nat.sum_four_squares (d.num.toNat * d.den)
  have hnum : (d.num.toNat : ℤ) = d.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hd)
  have hden : (0:ℚ) < d.den := by exact_mod_cast d.den_pos
  refine ⟨![(a:ℚ) / d.den, b / d.den, c / d.den, e / d.den], ?_⟩
  simp only [Fin.sum_univ_four]
  simp
  have h' : ((a:ℚ)^2 + b^2 + c^2 + e^2) = (d.num : ℚ) * d.den := by
    have := congrArg (fun t : ℕ => (t : ℚ)) h
    push_cast at this
    rw [this]
    have : ((d.num.toNat : ℕ) : ℚ) = d.num := by exact_mod_cast hnum
    rw [this]
  have : ((a:ℚ)/d.den)^2 + (b/d.den)^2 + (c/d.den)^2 + (e/d.den)^2 = (a^2+b^2+c^2+e^2)/(d.den)^2 := by
    field_simp
  rw [this, h']
  calc ((d.num:ℚ) * d.den) / (d.den) ^ 2 = (d.num:ℚ) / d.den := by field_simp
    _ = d := Rat.num_div_den d

/-- `S = diag(right multiplication by g_i) (U ⊗ I_4)`. -/
def Smat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (g : Fin n → Fin 4 → ℚ) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℚ :=
  fun ik lm => U ik.1 lm.1 * quatR (g ik.1) ik.2 lm.2

lemma Smat_gram {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) (g : Fin n → Fin 4 → ℚ)
    (hg : ∀ i, ∑ j, g i j ^ 2 = d i) :
    (Smat U g)ᵀ * Smat U g = (Uᵀ * diagonal d * U) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  ext ⟨l, m⟩ ⟨l', m'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Smat, transpose_apply, kronecker_apply]
  have h1 : ∀ i, ∑ k, quatR (g i) k m * quatR (g i) k m' = d i * (1 : Matrix (Fin 4) (Fin 4) ℚ) m m' := by
    intro i
    have := congrFun (congrFun (quatR_mul (g i)) m) m'
    simpa [Matrix.mul_apply, hg i] using this
  have h2 : ∀ i, ∑ k, U i l * quatR (g i) k m * (U i l' * quatR (g i) k m')
      = U i l * U i l' * (d i * (1 : Matrix (Fin 4) (Fin 4) ℚ) m m') := by
    intro i
    rw [← h1 i, mul_sum]
    refine sum_congr rfl fun k _ => by ring
  simp_rw [h2]
  have hG : (∑ j, (∑ j_1, U j_1 l * diagonal d j_1 j) * U j l') = ∑ i, U i l * d i * U i l' := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i (fun j _ hj => by simp [diagonal_apply, hj]) (by simp)]
    simp
  rw [hG, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

section conj
variable {n : ℕ}

lemma kron_one_pow (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    (A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  induction k with
  | zero => simp [Matrix.one_kronecker_one]
  | succ k ih => rw [pow_succ, ih, pow_succ, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

lemma aeval_kron_one (A : Matrix (Fin n) (Fin n) ℚ) (p : Polynomial ℚ) :
    Polynomial.aeval (A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) p
      = (Polynomial.aeval A p) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.add_kronecker]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, kron_one_pow]
    simp only [← Algebra.smul_def, Matrix.smul_kronecker]

lemma aeval_conj_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (S Si A : Matrix ι ι ℚ)
    (h1 : S * Si = 1) (h2 : Si * S = 1) (p : Polynomial ℚ) :
    Polynomial.aeval (S * A * Si) p = S * Polynomial.aeval A p * Si := by
  have hpow : ∀ k : ℕ, (S * A * Si) ^ k = S * A ^ k * Si := by
    intro k
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc S * A ^ k * Si * (S * A * Si) = S * A ^ k * (Si * S) * A * Si := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, hpow]
    simp only [← Algebra.smul_def, Matrix.mul_smul, Matrix.smul_mul]

lemma S_isUnit (G : Matrix (Fin n) (Fin n) ℚ) (hG : IsUnit G.det)
    (S : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℚ)
    (hS : Sᵀ * S = G ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) : IsUnit S.det := by
  have h : (G ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * (G⁻¹ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv G hG, Matrix.mul_one, Matrix.one_kronecker_one]
  have hd : IsUnit (Sᵀ * S).det := by
    rw [hS]; exact Matrix.isUnit_det_of_right_inverse h
  rw [det_mul, det_transpose] at hd
  exact (IsUnit.mul_iff.mp hd).1

/-- conjugating `ζ ⊗ I_4` by `S`: orthogonal, intertwined with `ζ ⊗ I_4`, annihilated by `p` if `ζ` is. -/
theorem conj_properties (G ζ0 : Matrix (Fin n) (Fin n) ℚ) (hG : IsUnit G.det)
    (hζ : ζ0ᵀ * G * ζ0 = G) (S : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℚ)
    (hS : Sᵀ * S = G ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) (p : Polynomial ℚ)
    (hp : Polynomial.aeval ζ0 p = 0) :
    IsUnit S.det ∧
    (S * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹)ᵀ * (S * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹) = 1 ∧
    (S * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹) * S = S * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) ∧
    Polynomial.aeval (S * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹) p = 0 := by
  have hu := S_isUnit G hG S hS
  have h1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hu
  have h2 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hu
  refine ⟨hu, ?_, ?_, ?_⟩
  · have hK : (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ))ᵀ * (Sᵀ * S) * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ))
        = Sᵀ * S := by
      rw [hS, show (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ))ᵀ = ζ0ᵀ ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ) from by rw [← transpose_one (n := Fin 4) (α := ℚ), ← kroneckerMap_transpose, transpose_one, transpose_one], ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, hζ]
      simp
    have hT : (S⁻¹)ᵀ * Sᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    have e : ((S * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹))ᵀ * (S * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹)
        = (S⁻¹)ᵀ * ((ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ))ᵀ * (Sᵀ * S) * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ))) * S⁻¹ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [e, hK]
    calc (S⁻¹)ᵀ * (Sᵀ * S) * S⁻¹ = ((S⁻¹)ᵀ * Sᵀ) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT, h1, Matrix.mul_one]
  · rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  · rw [aeval_conj_inv S S⁻¹ _ h1 h2, aeval_kron_one, hp]; simp
end conj

section lemma25
variable {n : ℕ}
lemma G_isUnit (G U : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) (hU : U.BlockTriangular id)
    (hU1 : ∀ i, U i i = 1) (hd : ∀ i, 0 < d i) (hGU : G = Uᵀ * diagonal d * U) : IsUnit G.det := by
  have hdetU : U.det = 1 := by rw [Matrix.det_of_upperTriangular hU]; simp [hU1]
  rw [hGU, det_mul, det_mul, det_transpose, hdetU, det_diagonal]
  simp only [one_mul, mul_one]
  exact (Finset.prod_pos fun i _ => hd i).ne'.isUnit

lemma exists_S (G U : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) (hd : ∀ i, 0 < d i)
    (hGU : G = Uᵀ * diagonal d * U) :
    ∃ S : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℚ, Sᵀ * S = G ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  choose g hg using fun i => ratFourSquares (d i) (hd i).le
  exact ⟨Smat U g, by rw [hGU]; exact Smat_gram U d g hg⟩

/-- Lemma 25 (algebraic content): four copies of a module lattice with Gram matrix `G`. -/
theorem lemma25 (G ζ0 U : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) (p : Polynomial ℚ)
    (hU : U.BlockTriangular id) (hU1 : ∀ i, U i i = 1) (hd : ∀ i, 0 < d i)
    (hGU : G = Uᵀ * diagonal d * U) (hζ : ζ0ᵀ * G * ζ0 = G) (hp : Polynomial.aeval ζ0 p = 0) :
    (∃ S : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℚ, Sᵀ * S = G ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) ∧
    ∀ S : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℚ, Sᵀ * S = G ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ) →
      IsUnit S.det ∧
      (S * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹)ᵀ * (S * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹) = 1 ∧
      (S * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹) * S = S * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) ∧
      Polynomial.aeval (S * (ζ0 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℚ)) * S⁻¹) p = 0 :=
  ⟨exists_S G U d hd hGU, fun S hS => conj_properties G ζ0 (G_isUnit G U d hU hU1 hd hGU) hζ S hS p hp⟩

/-- Non-vacuity: `c = 3`, `G = [[1,-1/2],[-1/2,1]]` (determinant `3/4`, not a square). -/
theorem lemma25_nonvacuous : ∃ (G ζ0 U : Matrix (Fin 2) (Fin 2) ℚ) (d : Fin 2 → ℚ),
    (∀ i, 0 < d i) ∧ G = Uᵀ * diagonal d * U ∧ ζ0ᵀ * G * ζ0 = G ∧ G.det = 3/4 ∧
    Polynomial.aeval ζ0 (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) = 0 := by
  refine ⟨!![1, -1/2; -1/2, 1], !![0, -1; 1, -1], !![1, -1/2; 0, 1], ![1, 3/4], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · simp [Matrix.det_fin_two]; norm_num
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
end lemma25

/-- `log (4 x) ≤ 3 log x` for `x ≥ 2`. -/
lemma log_four_mul_le {x : ℝ} (hx : 2 ≤ x) : Real.log (4 * x) ≤ 3 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h2 : Real.log 4 ≤ 2 * Real.log x := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    push_cast; linarith
  rw [Real.log_mul (by norm_num) hx0.ne']; linarith

lemma sqrt_four_mul {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
  rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Lower bound on `q` for rank `4d` follows from that for rank `d` when `C ≥ 6 C'`. -/
lemma q_bound_four {C C' β x q : ℝ} (hC' : 0 ≤ C') (hCC : 6 * C' ≤ C) (hβ : 0 ≤ β) (hx : 2 ≤ x)
    (hq : C * β * Real.sqrt x * Real.log x ≤ q) :
    C' * β * Real.sqrt (4 * x) * Real.log (4 * x) ≤ q := by
  have hx0 : 0 ≤ x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [sqrt_four_mul hx0]
  have h1 := log_four_mul_le hx
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  calc C' * β * (2 * Real.sqrt x) * Real.log (4 * x)
      ≤ C' * β * (2 * Real.sqrt x) * (3 * Real.log x) := by gcongr
    _ = (6 * C') * β * Real.sqrt x * Real.log x := by ring
    _ ≤ C * β * Real.sqrt x * Real.log x := by gcongr
    _ ≤ q := hq

/-- `ε = (δ/(ndm))^C ≤ ε' = (δ/(4ndm))^{C'}` when `C ≥ 6C'`, `C' > 0`, `nd ≥ 2`. -/
lemma eps_mono {C C' δ x : ℝ} (hC' : 0 < C') (hCC : 6 * C' ≤ C) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : 2 ≤ x) :
    (δ / x) ^ C ≤ (δ / (4 * x)) ^ C' := by
  have hx0 : 0 < x := by linarith
  set y := δ / x with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 / 2 := by
    rw [hy, div_le_iff₀ hx0]; nlinarith
  have h4 : δ / (4 * x) = y / 4 := by rw [hy]; field_simp
  rw [h4]
  have hC : 0 < C := by linarith
  have e1 : y ^ C ≤ y ^ (6 * C') :=
    Real.rpow_le_rpow_of_exponent_ge hy0 (by linarith) hCC
  have e2 : y ^ (6 * C') = (y ^ (6:ℕ)) ^ C' := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have e3 : y ^ (6:ℕ) ≤ y / 4 := by
    have : y ^ 5 ≤ (1/2) ^ 5 := pow_le_pow_left₀ hy0.le hy1 5
    have h5 : y ^ 5 ≤ 1 / 4 := by nlinarith
    calc y ^ 6 = y * y ^ 5 := by ring
      _ ≤ y * (1 / 4) := by gcongr
      _ = y / 4 := by ring
  calc y ^ C ≤ (y ^ (6:ℕ)) ^ C' := e1.trans e2.le
    _ ≤ (y / 4) ^ C' := Real.rpow_le_rpow (by positivity) e3 hC'.le

/-- `4 x ≥ ... `: log of the 4-fold quantity in the approximation factor. -/
lemma factor_four {C C' β a L : ℝ} (hC' : 0 ≤ C') (hCC : 6 * C' ≤ C) (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (hL0 : 0 ≤ L) (hL : 0 ≤ Real.log (4 * L)) (hLL : Real.log (4 * L) ≤ 3 * Real.log L)
    (hlog : 0 ≤ Real.log L) :
    C' * β * Real.sqrt (4 * a * Real.log (4 * L)) ≤ 4 * C * β * Real.sqrt (a * Real.log L) := by
  have hC : 0 ≤ C := by linarith
  have ht : 0 ≤ a * Real.log L := mul_nonneg ha hlog
  have h1 : Real.sqrt (4 * a * Real.log (4 * L)) ≤ 4 * Real.sqrt (a * Real.log L) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt ht]
    nlinarith [mul_nonneg ha hlog, mul_nonneg ha hL]
  calc C' * β * Real.sqrt (4 * a * Real.log (4 * L))
      ≤ C' * β * (4 * Real.sqrt (a * Real.log L)) := by gcongr
    _ = (4 * C') * β * Real.sqrt (a * Real.log L) := by ring
    _ ≤ 4 * C * β * Real.sqrt (a * Real.log L) := by gcongr; linarith
section select
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- indices `i` whose image is not in the span of the images of earlier indices -/
noncomputable def selSet {M : ℕ} (π : F →ₗ[ℝ] E) (v : Fin M → F) : Finset (Fin M) :=
  open Classical in
  univ.filter fun i => π (v i) ∉ Submodule.span ℝ ((fun k => π (v k)) '' {k | k < i})

lemma mem_span_sel {M : ℕ} (π : F →ₗ[ℝ] E) (v : Fin M → F) (i : Fin M) :
    π (v i) ∈ Submodule.span ℝ ((fun k => π (v k)) '' {k | k ∈ selSet π v ∧ k ≤ i}) := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    by_cases hi : i ∈ selSet π v
    · exact Submodule.subset_span ⟨i, ⟨hi, le_refl _⟩, rfl⟩
    · have h : π (v i) ∈ Submodule.span ℝ ((fun k => π (v k)) '' {k | k < i}) := by
        by_contra hn
        exact hi (by simp [selSet, hn])
      refine Submodule.span_le.mpr ?_ h
      rintro _ ⟨k, hk, rfl⟩
      refine Submodule.span_mono ?_ (ih k hk)
      rintro _ ⟨j, ⟨hj1, hj2⟩, rfl⟩
      exact ⟨j, ⟨hj1, hj2.trans hk.le⟩, rfl⟩

lemma sel_linIndep {M : ℕ} (π : F →ₗ[ℝ] E) (v : Fin M → F) :
    LinearIndependent ℝ (fun i : (selSet π v : Set (Fin M)) => π (v i)) := by
  classical
  rw [linearIndependent_iff']
  intro s a hs
  by_contra hne
  push_neg at hne
  obtain ⟨j0, hj0s, hj0a⟩ := hne
  set t := s.filter (fun j => a j ≠ 0) with ht
  have htne : t.Nonempty := ⟨j0, by simp [ht, hj0s, hj0a]⟩
  set m := t.image (fun j : (selSet π v : Set (Fin M)) => (j : Fin M)) with hm
  have hmne : m.Nonempty := htne.image _
  set i0 := m.max' hmne with hi0
  obtain ⟨j1, hj1t, hj1⟩ := Finset.mem_image.mp (Finset.max'_mem m hmne)
  have hj1s : j1 ∈ s := (Finset.mem_filter.mp hj1t).1
  have hj1a : a j1 ≠ 0 := (Finset.mem_filter.mp hj1t).2
  have hj1sel : (j1 : Fin M) ∈ selSet π v := j1.2
  -- all other indices with nonzero coefficient are smaller
  have hlt : ∀ j ∈ s, j ≠ j1 → a j ≠ 0 → (j : Fin M) < j1 := by
    intro j hj hjn hja
    have hle : (j : Fin M) ≤ i0 :=
      Finset.le_max' m _ (Finset.mem_image.mpr ⟨j, by simp [ht, hj, hja], rfl⟩)
    have hi0j : i0 = (j1 : Fin M) := hj1.symm
    rw [hi0j] at hle
    exact lt_of_le_of_ne hle (fun h => hjn (Subtype.ext h))
  have hsum : a j1 • π (v j1) = - ∑ j ∈ s.erase j1, a j • π (v j) := by
    have := Finset.add_sum_erase s (fun j => a j • π (v j)) hj1s
    rw [hs] at this
    exact eq_neg_of_add_eq_zero_left this
  have hmem : π (v j1) ∈ Submodule.span ℝ ((fun k => π (v k)) '' {k | k < (j1 : Fin M)}) := by
    have h1 : a j1 • π (v j1) ∈ Submodule.span ℝ ((fun k => π (v k)) '' {k | k < (j1 : Fin M)}) := by
      rw [hsum]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
      by_cases hja : a j = 0
      · simp [hja]
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_, rfl⟩)
        exact hlt j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) hja
    have := Submodule.smul_mem _ (a j1)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hj1a, one_smul] at this
  simp only [selSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj1sel
  exact hj1sel hmem


lemma sel_card {M : ℕ} [FiniteDimensional ℝ E] (π : F →ₗ[ℝ] E) (v : Fin M → F)
    (hspan : ⊤ ≤ Submodule.span ℝ (Set.range fun i => π (v i))) :
    (selSet π v).card = Module.finrank ℝ E := by
  have hli := sel_linIndep π v
  have hle : (selSet π v).card ≤ Module.finrank ℝ E := by
    simpa using hli.fintype_card_le_finrank
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun i : (selSet π v : Set (Fin M)) => π (v i)) := by
    refine hspan.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have := mem_span_sel π v i
    refine Submodule.span_mono ?_ this
    rintro _ ⟨j, ⟨hj, _⟩, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩
  have h2 : Module.finrank ℝ E ≤ (selSet π v).card := by
    have := finrank_span_eq_card hli
    have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : (selSet π v : Set (Fin M)) => π (v i))) = Module.finrank ℝ E := by
      rw [eq_top_iff.mpr hsp, finrank_top]
    rw [h3] at this
    simp at this
    omega
  exact le_antisymm hle h2

theorem select_proj {M : ℕ} [FiniteDimensional ℝ E] (π : F →ₗ[ℝ] E) (v : Fin M → F)
    (hspan : ⊤ ≤ Submodule.span ℝ (Set.range fun i => π (v i))) :
    ∃ idx : Fin (Module.finrank ℝ E) → Fin M, StrictMono idx ∧
      LinearIndependent ℝ (fun j => π (v (idx j))) ∧
      ∀ i, π (v i) ∈ Submodule.span ℝ ((fun j => π (v (idx j))) '' {j | idx j ≤ i}) := by
  have hc := sel_card π v hspan
  refine ⟨(selSet π v).orderEmbOfFin hc, ((selSet π v).orderEmbOfFin hc).strictMono, ?_, ?_⟩
  · have hli := sel_linIndep π v
    have := hli.comp (fun j => (⟨(selSet π v).orderEmbOfFin hc j, by
      simpa using (selSet π v).orderEmbOfFin_mem hc j⟩ : (selSet π v : Set (Fin M))))
      (fun a b h => ((selSet π v).orderEmbOfFin hc).strictMono |>.injective (by simpa using h))
    exact this
  · intro i
    have := mem_span_sel π v i
    refine Submodule.span_mono ?_ this
    rintro _ ⟨k, ⟨hk, hki⟩, rfl⟩
    have hk' : k ∈ Set.range ((selSet π v).orderEmbOfFin hc) := by
      rw [Finset.range_orderEmbOfFin]; exact hk
    obtain ⟨j, rfl⟩ := hk'
    exact ⟨j, hki, rfl⟩

end select

section cover
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First property of Theorem 21(a): every nonzero sublattice `L' ≤ L` lies in the span of the
vectors of `v` of norm at most `K * η(L')`. -/
def CoverProp (η : Submodule ℤ E → ℝ) (K : ℝ) {N : ℕ} (L : Submodule ℤ E) (v : Fin N → E) : Prop :=
  ∀ L' : Submodule ℤ E, L' ≤ L → L' ≠ ⊥ →
    (L' : Set E) ⊆ Submodule.span ℝ {x | ∃ i, x = v i ∧ ‖v i‖ ≤ K * η L'}

/-- Step of the proof of Theorem 21(c): projecting the output for four copies to the first copy. -/
theorem cover_project {M : ℕ} [FiniteDimensional ℝ E]
    (π : F →ₗ[ℝ] E) (ι : E →ₗ[ℝ] F) (hπι : ∀ x, π (ι x) = x) (hπ : ∀ x, ‖π x‖ ≤ ‖x‖)
    (Λ : Submodule ℤ E) (ΛF : Submodule ℤ F) (hιΛ : ∀ x ∈ Λ, ι x ∈ ΛF) (hπΛ : ∀ x ∈ ΛF, π x ∈ Λ)
    (ηF : Submodule ℤ F → ℝ) (η1 η2 : Submodule ℤ E → ℝ)
    (hη : ∀ L' ≤ Λ, ηF (L'.map (ι.toAddMonoidHom.toIntLinearMap)) = η1 L')
    (hη12 : ∀ L', η1 L' ≤ η2 L') (hη1 : ∀ L', 0 ≤ η1 L')
    {K K2 : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ K2)
    (v' : Fin M → F) (hv'Λ : ∀ i, v' i ∈ ΛF) (hsort : Monotone fun i => ‖v' i‖)
    (hspan : ⊤ ≤ Submodule.span ℝ (Set.range fun i => π (v' i)))
    (hcov : CoverProp ηF K ΛF v') :
    ∃ v : Fin (Module.finrank ℝ E) → E, LinearIndependent ℝ v ∧ (∀ j, v j ∈ Λ) ∧
      CoverProp η2 K2 Λ v := by
  obtain ⟨idx, hidx, hli, hmem⟩ := select_proj π v' hspan
  refine ⟨fun j => π (v' (idx j)), hli, fun j => hπΛ _ (hv'Λ _), ?_⟩
  intro L' hL'Λ hL'0
  set L'F := L'.map (ι.toAddMonoidHom.toIntLinearMap) with hL'F
  have hle : L'F ≤ ΛF := by
    rintro _ ⟨x, hx, rfl⟩
    exact hιΛ x (hL'Λ hx)
  have hne : L'F ≠ ⊥ := by
    intro h
    apply hL'0
    rw [eq_bot_iff]
    intro x hx
    have : ι x ∈ L'F := ⟨x, hx, rfl⟩
    rw [h] at this
    have h0 : ι x = 0 := by simpa using this
    have := hπι x
    rw [h0, map_zero] at this
    simp [← this]
  intro x hx
  have h1 : ι x ∈ Submodule.span ℝ {y | ∃ i, y = v' i ∧ ‖v' i‖ ≤ K * ηF L'F} :=
    hcov L'F hle hne ⟨x, hx, rfl⟩
  have h2 : x ∈ Submodule.span ℝ ((fun y => π y) '' {y | ∃ i, y = v' i ∧ ‖v' i‖ ≤ K * ηF L'F}) := by
    have := Submodule.apply_mem_span_image_of_mem_span π h1
    simpa [hπι] using this
  have hT : K * ηF L'F ≤ K2 * η2 L' := by
    rw [hη L' hL'Λ]; exact mul_le_mul hK (hη12 L') (hη1 L') (hK0.trans hK)
  have key : Submodule.span ℝ ((fun y => π y) '' {y | ∃ i, y = v' i ∧ ‖v' i‖ ≤ K * ηF L'F}) ≤
      Submodule.span ℝ {x | ∃ j, x = π (v' (idx j)) ∧ ‖π (v' (idx j))‖ ≤ K2 * η2 L'} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl, hi⟩, rfl⟩
    refine Submodule.span_le.mpr ?_ (hmem i)
    rintro _ ⟨j, hj, rfl⟩
    refine Submodule.subset_span ⟨j, rfl, ?_⟩
    calc ‖π (v' (idx j))‖ ≤ ‖v' (idx j)‖ := hπ _
      _ ≤ ‖v' i‖ := hsort hj
      _ ≤ _ := hi.trans hT
  exact key h2

end cover

/-- Rayleigh bound for a real symmetric matrix all of whose real eigenvalues are `≤ B`. -/
lemma rayleigh_le {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (hW : Wᵀ = W) (B : ℝ)
    (h : ∀ (l : ℝ) (x : ι → ℝ), x ≠ 0 → W *ᵥ x = l • x → l ≤ B) (x : ι → ℝ) :
    x ⬝ᵥ (W *ᵥ x) ≤ B * (x ⬝ᵥ x) := by
  set A : Matrix ι ι ℝ := B • (1 : Matrix ι ι ℝ) - W with hA
  have hAh : A.IsHermitian := by
    simp [Matrix.IsHermitian, hA, conjTranspose_eq_transpose_of_trivial, hW]
  have hpsd : A.PosSemidef := by
    rw [hAh.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
    intro j
    simp only [Pi.zero_apply]
    have hev := hAh.mulVec_eigenvectorBasis j
    have hne : (⇑(hAh.eigenvectorBasis j) : ι → ℝ) ≠ 0 := by
      intro h0
      have := (hAh.eigenvectorBasis).orthonormal.ne_zero j
      apply this
      ext i; exact congrFun h0 i
    have hWx : W *ᵥ (⇑(hAh.eigenvectorBasis j) : ι → ℝ) = (B - hAh.eigenvalues j) • ⇑(hAh.eigenvectorBasis j) := by
      have : A *ᵥ (⇑(hAh.eigenvectorBasis j) : ι → ℝ) = B • (⇑(hAh.eigenvectorBasis j) : ι → ℝ) - W *ᵥ ⇑(hAh.eigenvectorBasis j) := by
        simp [hA, sub_mulVec, smul_mulVec]
      rw [hev] at this
      ext i
      have := congrFun this i
      simp at this ⊢
      linarith
    have := h _ _ hne hWx
    linarith
  have := hpsd.dotProduct_mulVec_nonneg x
  simp only [star_trivial, hA, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, one_mulVec] at this
  simp at this
  linarith

lemma aeval_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) (l : ℂ)
    (hv : A *ᵥ v = l • v) (r : ℂ[X]) : aeval A r *ᵥ v = r.eval l • v := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial]
    have : ∀ k : ℕ, (A ^ k) *ᵥ v = l ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, pow_succ]
    rw [← Algebra.smul_def, smul_mulVec, this, smul_smul]

lemma dvd_comp_of_roots (c : ℕ) (hc : 0 < c) (qC : ℂ[X]) (r : ℂ[X])
    (hr : ∀ ω ∈ primitiveRoots c ℂ, r.eval (qC.eval ω) = 0) :
    cyclotomic c ℂ ∣ r.comp qC := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / c)) c :=
    Complex.isPrimitiveRoot_exp c hc.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hprim]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro a _ b _ hab
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hab).isUnit
  · intro ω hω
    exact dvd_iff_isRoot.mpr (by simp [eval_comp, hr ω hω])

/-- `ȳ` for `y = p(ζ_c)`: `p(X^{c-1})`, since `ζ_c^{c-1} = ζ_c^{-1}`. -/
noncomputable def conjPoly (c : ℕ) (p : ℝ[X]) : ℝ[X] := p.comp (X ^ (c - 1))

/-- `n ‖y‖² = ∑_σ |σ(y)|²` for `y = p(ζ_c)`. -/
noncomputable def sigmaSq (c : ℕ) (p : ℝ[X]) : ℝ := ∑ ω ∈ primitiveRoots c ℂ, ‖aeval ω p‖ ^ 2

lemma aeval_conjPoly_prim {c : ℕ} (hc : 0 < c) (p : ℝ[X]) {ω : ℂ} (hω : ω ∈ primitiveRoots c ℂ) :
    aeval ω (conjPoly c p) = starRingEnd ℂ (aeval ω p) := by
  have hprim : IsPrimitiveRoot ω c := (mem_primitiveRoots hc).mp hω
  unfold conjPoly
  rw [aeval_comp]
  simp only [map_pow, aeval_X]
  have hinv : ω ^ (c - 1) = starRingEnd ℂ ω := by
    have h1 : ω ^ c = 1 := hprim.pow_eq_one
    have h2 : ‖ω‖ = 1 := hprim.norm'_eq_one hc.ne'
    have h3 : ω ^ (c - 1) * ω = 1 := by rw [← pow_succ, Nat.sub_add_cancel hc, h1]
    have h4 : ω * starRingEnd ℂ ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]; simp
    have hne : ω ≠ 0 := hprim.ne_zero hc.ne'
    calc ω ^ (c - 1) = ω ^ (c - 1) * (ω * starRingEnd ℂ ω) := by rw [h4, mul_one]
      _ = (ω ^ (c - 1) * ω) * starRingEnd ℂ ω := by ring
      _ = _ := by rw [h3, one_mul]
  rw [hinv]
  exact (aeval_algHom_apply (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) ω p)

section eig
variable {N : ℕ}

/-- complexification of real matrices as an `ℝ`-algebra map -/
noncomputable abbrev cplx : Matrix (Fin N) (Fin N) ℝ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  (Complex.ofRealAm : ℝ →ₐ[ℝ] ℂ).mapMatrix

lemma aeval_cplx (ζ : Matrix (Fin N) (Fin N) ℝ) (q : ℝ[X]) :
    aeval (cplx ζ) (q.map (algebraMap ℝ ℂ)) = cplx (aeval ζ q) := by
  rw [aeval_map_algebraMap]
  exact aeval_algHom_apply cplx ζ q

lemma eig_sq {c : ℕ} (hc : 0 < c) (ζ : Matrix (Fin N) (Fin N) ℝ)
    (hΦ : aeval ζ (cyclotomic c ℝ) = 0) (p : ℝ[X]) (l : ℝ) (x : Fin N → ℝ) (hx : x ≠ 0)
    (hW : aeval ζ (conjPoly c p * p) *ᵥ x = l • x) :
    ∃ ω ∈ primitiveRoots c ℂ, l = ‖aeval ω p‖ ^ 2 := by
  set q : ℝ[X] := conjPoly c p * p with hq
  set qC : ℂ[X] := q.map (algebraMap ℝ ℂ) with hqC
  set r : ℂ[X] := ∏ ω ∈ primitiveRoots c ℂ, (X - C (((‖aeval ω p‖ ^ 2 : ℝ)) : ℂ)) with hr
  have hroot : ∀ ω ∈ primitiveRoots c ℂ, r.eval (qC.eval ω) = 0 := by
    intro ω hω
    have : qC.eval ω = (((‖aeval ω p‖ ^ 2 : ℝ)) : ℂ) := by
      rw [hqC, eval_map_algebraMap, hq, map_mul, aeval_conjPoly_prim hc p hω, Complex.conj_mul']
      simp
    rw [this, hr, eval_prod]
    exact Finset.prod_eq_zero hω (by simp)
  have hdvd := dvd_comp_of_roots c hc qC r hroot
  obtain ⟨g, hg⟩ := hdvd
  have hΦC : aeval (cplx ζ) (cyclotomic c ℂ) = 0 := by
    rw [← map_cyclotomic c (algebraMap ℝ ℂ), aeval_cplx, hΦ, map_zero]
  have h0 : aeval (cplx ζ) (r.comp qC) = 0 := by
    rw [hg, map_mul, hΦC, zero_mul]
  rw [aeval_comp, hqC, aeval_cplx] at h0
  set xC : Fin N → ℂ := fun i => (x i : ℂ) with hxC
  have hWC : cplx (aeval ζ q) *ᵥ xC = (l : ℂ) • xC := by
    ext i
    have := congrFun hW i
    simp [hxC, Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply] at this ⊢
    exact_mod_cast this
  have := aeval_eigen _ xC l hWC r
  rw [h0] at this
  have hxne : xC ≠ 0 := by
    intro h; apply hx; ext i; simpa [hxC] using congrFun h i
  have hev : r.eval (l : ℂ) = 0 := by
    by_contra hne
    have : (r.eval (l:ℂ)) • xC = 0 := by simpa using this.symm
    exact hxne (by simpa [hne] using this)
  rw [hr, eval_prod] at hev
  obtain ⟨ω, hω, hz⟩ := Finset.prod_eq_zero_iff.mp hev
  refine ⟨ω, hω, ?_⟩
  have : (l : ℂ) = (((‖aeval ω p‖ ^ 2 : ℝ)) : ℂ) := by simpa [sub_eq_zero] using hz
  exact_mod_cast this
end eig

section lemma24
variable {N : ℕ} {c : ℕ}

lemma pow_eq_one_of_cyc (hc : 0 < c) {ζ : Matrix (Fin N) (Fin N) ℝ}
    (hΦ : aeval ζ (cyclotomic c ℝ) = 0) : ζ ^ c = 1 := by
  obtain ⟨g, hg⟩ := cyclotomic.dvd_X_pow_sub_one c ℝ
  have := congrArg (aeval ζ) hg
  rw [map_mul, hΦ, zero_mul] at this
  simpa [sub_eq_zero] using this

lemma aeval_transpose (ζ : Matrix (Fin N) (Fin N) ℝ) (p : ℝ[X]) :
    aeval (ζᵀ) p = (aeval ζ p)ᵀ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, transpose_add]
  | monomial k a =>
    simp only [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow]

/-- Lemma 24(a): `M(ȳ) = M(y)ᵀ`. -/
theorem lemma24a_transpose (hc : 0 < c) {ζ : Matrix (Fin N) (Fin N) ℝ} (hζ : ζᵀ * ζ = 1)
    (hΦ : aeval ζ (cyclotomic c ℝ) = 0) (p : ℝ[X]) :
    aeval ζ (conjPoly c p) = (aeval ζ p)ᵀ := by
  have hpow := pow_eq_one_of_cyc hc hΦ
  unfold conjPoly
  rw [aeval_comp]
  simp only [map_pow, aeval_X]
  have := transpose_pow_eq hζ hpow (j := 1) hc
  rw [pow_one] at this
  rw [← this, aeval_transpose]

lemma le_sigmaSq (p : ℝ[X]) {ω : ℂ} (hω : ω ∈ primitiveRoots c ℂ) : ‖aeval ω p‖ ^ 2 ≤ sigmaSq c p :=
  Finset.single_le_sum (f := fun ω => ‖aeval ω p‖ ^ 2) (fun _ _ => sq_nonneg _) hω

lemma sigmaSq_nonneg (p : ℝ[X]) : 0 ≤ sigmaSq c p := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sigmaSq_conj (hc : 0 < c) (p : ℝ[X]) : sigmaSq c (conjPoly c p) = sigmaSq c p := by
  unfold sigmaSq
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [aeval_conjPoly_prim hc p hω, Complex.norm_conj]

/-- Lemma 24(a): `‖M(y)‖² ≤ B` for every common bound `B` of the `|σ(y)|²`
(so `‖M(y)‖ = max_σ |σ(y)| ≤ n^{1/2} ‖y‖` once `B = sigmaSq`). -/
theorem lemma24a_opnorm (hc : 0 < c) {ζ : Matrix (Fin N) (Fin N) ℝ} (hζ : ζᵀ * ζ = 1)
    (hΦ : aeval ζ (cyclotomic c ℝ) = 0) (p : ℝ[X]) (B : ℝ)
    (hB : ∀ ω ∈ primitiveRoots c ℂ, ‖aeval ω p‖ ^ 2 ≤ B) (x : Fin N → ℝ) :
    nsq (aeval ζ p *ᵥ x) ≤ B * nsq x := by
  have hW : (aeval ζ p)ᵀ * aeval ζ p = aeval ζ (conjPoly c p * p) := by
    rw [map_mul, lemma24a_transpose hc hζ hΦ]
  have hsym : (aeval ζ (conjPoly c p * p))ᵀ = aeval ζ (conjPoly c p * p) := by
    rw [← hW, transpose_mul, transpose_transpose]
  have h1 : nsq (aeval ζ p *ᵥ x) = x ⬝ᵥ (aeval ζ (conjPoly c p * p) *ᵥ x) := by
    unfold nsq
    rw [mulVec_dot', mulVec_mulVec, hW]
  rw [h1]
  refine rayleigh_le _ hsym B (fun l y hy hWy => ?_) x
  obtain ⟨ω, hω, rfl⟩ := eig_sq hc ζ hΦ p l y hy hWy
  exact hB ω hω

theorem lemma24a_opnorm' (hc : 0 < c) {ζ : Matrix (Fin N) (Fin N) ℝ} (hζ : ζᵀ * ζ = 1)
    (hΦ : aeval ζ (cyclotomic c ℝ) = 0) (p : ℝ[X]) (x : Fin N → ℝ) :
    nsq (aeval ζ p *ᵥ x) ≤ sigmaSq c p * nsq x :=
  lemma24a_opnorm hc hζ hΦ p _ (fun _ hω => le_sigmaSq p hω) x

/-- `Σ_z = ∑ M(z_i) M(z_i)ᵀ`. -/
noncomputable def Sigma {m : ℕ} (ζ : Matrix (Fin N) (Fin N) ℝ) (z : Fin m → ℝ[X]) :
    Matrix (Fin N) (Fin N) ℝ := ∑ i, aeval ζ (z i) * (aeval ζ (z i))ᵀ

/-- Lemma 24(b), first claim: `Σ_z = M(∑ z_i z̄_i)`. -/
theorem lemma24b_eq {m : ℕ} (hc : 0 < c) {ζ : Matrix (Fin N) (Fin N) ℝ} (hζ : ζᵀ * ζ = 1)
    (hΦ : aeval ζ (cyclotomic c ℝ) = 0) (z : Fin m → ℝ[X]) :
    Sigma ζ z = aeval ζ (∑ i, z i * conjPoly c (z i)) := by
  unfold Sigma
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, lemma24a_transpose hc hζ hΦ]

theorem lemma24b_symm {m : ℕ} (ζ : Matrix (Fin N) (Fin N) ℝ) (z : Fin m → ℝ[X]) :
    (Sigma ζ z)ᵀ = Sigma ζ z := by
  unfold Sigma
  rw [transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_mul, transpose_transpose]

lemma Sigma_quad {m : ℕ} (ζ : Matrix (Fin N) (Fin N) ℝ) (z : Fin m → ℝ[X]) (x : Fin N → ℝ) :
    x ⬝ᵥ (Sigma ζ z *ᵥ x) = ∑ i, nsq ((aeval ζ (z i))ᵀ *ᵥ x) := by
  unfold Sigma
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold nsq
  rw [← mulVec_mulVec, dotProduct_comm, mulVec_dot']

/-- Lemma 24(b): `Σ_z` is positive semidefinite. -/
theorem lemma24b_psd {m : ℕ} (ζ : Matrix (Fin N) (Fin N) ℝ) (z : Fin m → ℝ[X]) (x : Fin N → ℝ) :
    0 ≤ x ⬝ᵥ (Sigma ζ z *ᵥ x) := by
  rw [Sigma_quad]; exact Finset.sum_nonneg fun i _ => nsq_nonneg _

/-- Lemma 24(b): `‖Σ_z‖ ≤ n ‖z‖²` (as a quadratic form bound; `n‖z‖² = ∑_i sigmaSq c z_i`). -/
theorem lemma24b_norm {m : ℕ} (hc : 0 < c) {ζ : Matrix (Fin N) (Fin N) ℝ} (hζ : ζᵀ * ζ = 1)
    (hΦ : aeval ζ (cyclotomic c ℝ) = 0) (z : Fin m → ℝ[X]) (x : Fin N → ℝ) :
    x ⬝ᵥ (Sigma ζ z *ᵥ x) ≤ (∑ i, sigmaSq c (z i)) * nsq x := by
  rw [Sigma_quad, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := lemma24a_opnorm' hc hζ hΦ (conjPoly c (z i)) x
  rw [sigmaSq_conj hc, lemma24a_transpose hc hζ hΦ] at this
  exact this

/-- Trace of `M(y)` compressed to the span `P` of a module lattice of conductor `c` and rank `k'`:
the trace of multiplication by `y` on a `K`-vector space of dimension `k'`, `K = ℚ(ζ_c)`, is
`k' · Tr_{K/ℚ}(y) = k' ∑_σ σ(y)` (the span meets every eigenspace of `ζ` in dimension `k'`). -/
def TraceFormula (c k' : ℕ) (ζ P : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ p : ℝ[X], trace (P * aeval ζ p) = k' * ∑ ω ∈ primitiveRoots c ℂ, (aeval ω p).re

/-- Lemma 24(b): the trace of `Σ_z` on the span of a module lattice of rank `k'` is `k' n ‖z‖²`. -/
theorem lemma24b_trace {m k' : ℕ} (hc : 0 < c) {ζ P : Matrix (Fin N) (Fin N) ℝ} (hζ : ζᵀ * ζ = 1)
    (hΦ : aeval ζ (cyclotomic c ℝ) = 0) (hT : TraceFormula c k' ζ P) (z : Fin m → ℝ[X]) :
    trace (P * Sigma ζ z) = k' * ∑ i, sigmaSq c (z i) := by
  rw [lemma24b_eq hc hζ hΦ, hT]
  congr 1
  unfold sigmaSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [map_sum, map_mul, aeval_conjPoly_prim hc _ hω, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj']
  simp [← Complex.ofReal_pow]

/-- Euclidean norm. -/
noncomputable def nrm (v : Fin N → ℝ) : ℝ := Real.sqrt (nsq v)

lemma nrm_nonneg (v : Fin N → ℝ) : 0 ≤ nrm v := Real.sqrt_nonneg _

lemma nrm_sq (v : Fin N → ℝ) : nrm v ^ 2 = nsq v := Real.sq_sqrt (nsq_nonneg v)

lemma nrm_add_le (u v : Fin N → ℝ) : nrm (u + v) ≤ nrm u + nrm v := by
  unfold nrm
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [nsq_add, add_sq, Real.sq_sqrt (nsq_nonneg u), Real.sq_sqrt (nsq_nonneg v)]
  have h := cs_dot u v
  have h2 : u ⬝ᵥ v ≤ Real.sqrt (nsq u) * Real.sqrt (nsq v) := by
    rw [← Real.sqrt_mul (nsq_nonneg u)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt h)
  linarith

lemma nrm_sum_le {m : ℕ} (v : Fin m → (Fin N → ℝ)) : nrm (∑ i, v i) ≤ ∑ i, nrm (v i) := by
  classical
  have : ∀ s : Finset (Fin m), nrm (∑ i ∈ s, v i) ≤ ∑ i ∈ s, nrm (v i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [nrm, nsq]
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (nrm_add_le _ _).trans (by linarith)
  exact this _

lemma nrm_mulVec_le (hc : 0 < c) {ζ : Matrix (Fin N) (Fin N) ℝ} (hζ : ζᵀ * ζ = 1)
    (hΦ : aeval ζ (cyclotomic c ℝ) = 0) (p : ℝ[X]) (x : Fin N → ℝ) :
    nrm (aeval ζ p *ᵥ x) ≤ Real.sqrt (sigmaSq c p) * nrm x := by
  unfold nrm
  rw [← Real.sqrt_mul (sigmaSq_nonneg p)]
  exact Real.sqrt_le_sqrt (lemma24a_opnorm' hc hζ hΦ p x)

/-- Lemma 24(c): `‖X z‖² ≤ n ‖z‖² ‖X‖_F²`. -/
theorem lemma24c {m : ℕ} (hc : 0 < c) {ζ : Matrix (Fin N) (Fin N) ℝ} (hζ : ζᵀ * ζ = 1)
    (hΦ : aeval ζ (cyclotomic c ℝ) = 0) (z : Fin m → ℝ[X]) (X : Fin m → (Fin N → ℝ)) :
    nsq (∑ i, aeval ζ (z i) *ᵥ X i) ≤ (∑ i, sigmaSq c (z i)) * ∑ i, nsq (X i) := by
  have h1 : nrm (∑ i, aeval ζ (z i) *ᵥ X i) ≤ Real.sqrt (∑ i, sigmaSq c (z i)) * Real.sqrt (∑ i, nsq (X i)) := by
    refine (nrm_sum_le _).trans ?_
    refine (Finset.sum_le_sum fun i _ => nrm_mulVec_le hc hζ hΦ (z i) (X i)).trans ?_
    have := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin m)) (f := fun i => sigmaSq c (z i))
      (g := fun i => nsq (X i)) (fun i => sigmaSq_nonneg _) (fun i => nsq_nonneg _)
    simpa [nrm] using this
  have h0 := nrm_nonneg (∑ i, aeval ζ (z i) *ᵥ X i)
  have := pow_le_pow_left₀ h0 h1 2
  rw [nrm_sq, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sigmaSq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => nsq_nonneg _)] at this
  exact this
end lemma24
section lemma22
open Classical
variable {A V : Type*} [CommRing A] [Fintype A] [AddCommGroup V] [Module A V] [Fintype V]

/-- the images `g_1, …, g_k` generate `V` as an `A`-module -/
def Generates {k : ℕ} (g : Fin k → V) : Prop := Submodule.span A (Set.range g) = ⊤

lemma span_equiv_eq_top {k : ℕ} (e : V ≃ₗ[A] (Fin k → A)) (g : Fin k → V) :
    Submodule.span A (Set.range fun i => e (g i)) = ⊤ ↔ Generates (A := A) g := by
  have hmap : Submodule.span A (Set.range fun i => e (g i)) =
      Submodule.map (e : V →ₗ[A] _) (Submodule.span A (Set.range g)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  unfold Generates
  rw [hmap]
  constructor
  · intro h
    have := Submodule.comap_map_eq_of_injective (f := e.toLinearMap) (by exact e.injective) (Submodule.span A (Set.range g))
    rw [h, Submodule.comap_top] at this
    exact this.symm
  · intro h
    rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

lemma generates_iff_isUnit {k : ℕ} (e : V ≃ₗ[A] (Fin k → A)) (g : Fin k → V) :
    Generates (A := A) g ↔ IsUnit (Matrix.of fun i l => e (g i) l).det := by
  refine (span_equiv_eq_top e g).symm.trans ?_
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_surjective_iff_isUnit]
  have hr : Set.range (Matrix.of fun i l => e (g i) l).vecMul = (Submodule.span A (Set.range fun i => e (g i)) : Set (Fin k → A)) := by
    ext y
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, by ext l; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, by ext l; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]⟩
  have : Function.Surjective (Matrix.of fun i l => e (g i) l).vecMul ↔
      Submodule.span A (Set.range fun i => e (g i)) = ⊤ := by
    rw [← Set.range_eq_univ, hr, Submodule.coe_eq_univ]
  exact this.symm

lemma card_V_eq {k : ℕ} (e : V ≃ₗ[A] (Fin k → A)) : Fintype.card V = Fintype.card A ^ k := by
  rw [Fintype.card_congr e.toEquiv]; simp

/-- the equivalence `V^k ≃ A^{k×k}` given by coordinates -/
noncomputable def coordEquiv {k : ℕ} (e : V ≃ₗ[A] (Fin k → A)) : (Fin k → V) ≃ Matrix (Fin k) (Fin k) A where
  toFun g := Matrix.of fun i l => e (g i) l
  invFun G := fun i => e.symm (G i)
  left_inv g := by
    funext i
    have : (Matrix.of fun i l => e (g i) l) i = e (g i) := rfl
    simp [this]
  right_inv G := by ext i l; simp

/-- Lemma 22(a), counting form: the proportion of generating `k`-tuples of `V` equals the proportion
of invertible matrices in `A^{k×k}` (cross-multiplied). -/
theorem lemma22a_count {k : ℕ} (e : V ≃ₗ[A] (Fin k → A)) :
    (univ.filter fun g : Fin k → V => Generates (A := A) g).card * Fintype.card A ^ (k * k)
      = (univ.filter fun G : Matrix (Fin k) (Fin k) A => IsUnit G.det).card * Fintype.card V ^ k := by
  have h1 : (univ.filter fun g : Fin k → V => Generates (A := A) g).card
      = (univ.filter fun G : Matrix (Fin k) (Fin k) A => IsUnit G.det).card := by
    refine Finset.card_equiv (coordEquiv e) ?_
    intro g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact generates_iff_isUnit e g
  rw [h1, card_V_eq e, ← pow_mul]

/-- Lemma 22(b): if `g_1, …, g_k` generate the free module `V` of rank `k`, then
`(c_i) ↦ ∑ c_i g_i` is an isomorphism `A^k → V`. -/
theorem lemma22b_iso {k : ℕ} (e : V ≃ₗ[A] (Fin k → A)) (g : Fin k → V) (hg : Generates (A := A) g) :
    Function.Bijective (Fintype.linearCombination A g : (Fin k → A) →ₗ[A] V) := by
  have hsurj : Function.Surjective (Fintype.linearCombination A g : (Fin k → A) →ₗ[A] V) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact hg
  refine ⟨?_, hsurj⟩
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, ?_⟩ |>.1
  simp [card_V_eq e]


/-- Lemma 13(b), as it enters Lemma 22(a): for the finite ring `A = R_q` the proportion of invertible
`k × k` matrices is at least `bound = e^{-4w}/(2 ln^{1/2}(2q))`. -/
def Lemma13b (A : Type*) [CommRing A] [Fintype A] (k : ℕ) (bound : ℝ) : Prop :=
  bound ≤ ((univ.filter fun G : Matrix (Fin k) (Fin k) A => IsUnit G.det).card : ℝ)
      / (Fintype.card A : ℝ) ^ (k * k)

/-- Lemma 22(a), probability form: a uniform `k`-tuple generates `V` with probability at least `bound`. -/
theorem lemma22a_prob {k : ℕ} (e : V ≃ₗ[A] (Fin k → A)) (bound : ℝ) (h13 : Lemma13b A k bound) :
    bound ≤ ((univ.filter fun g : Fin k → V => Generates (A := A) g).card : ℝ) / (Fintype.card V : ℝ) ^ k := by
  have hc := lemma22a_count e
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hc' : ((univ.filter fun g : Fin k → V => Generates (A := A) g).card : ℝ) * (Fintype.card A : ℝ) ^ (k * k)
      = ((univ.filter fun G : Matrix (Fin k) (Fin k) A => IsUnit G.det).card : ℝ) * (Fintype.card V : ℝ) ^ k := by
    exact_mod_cast hc
  unfold Lemma13b at h13
  have h1 : ((univ.filter fun g : Fin k → V => Generates (A := A) g).card : ℝ) / (Fintype.card V : ℝ) ^ k
      = ((univ.filter fun G : Matrix (Fin k) (Fin k) A => IsUnit G.det).card : ℝ) / (Fintype.card A : ℝ) ^ (k * k) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linarith
  rw [h1]; exact h13
end lemma22

section detlink
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- "the determinant is prime to `q`" iff "the columns span `(ℤ/q)^ι`". -/
theorem isCoprime_det_iff (q : ℕ) [NeZero q] (Γ : Matrix ι ι ℤ) :
    IsCoprime Γ.det (q : ℤ) ↔
      Submodule.span (ZMod q) (Set.range fun b : ι => fun a : ι => (Γ a b : ZMod q)) = ⊤ := by
  have h1 : IsCoprime Γ.det (q : ℤ) ↔ IsUnit (Γ.det : ZMod q) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm]
  have h2 : (Γ.det : ZMod q) = (Γ.map (Int.castRingHom (ZMod q))).det := by
    have := RingHom.map_det (Int.castRingHom (ZMod q)) Γ
    simpa using this
  rw [h1, h2, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  have hr : Set.range (Γ.map (Int.castRingHom (ZMod q))).mulVec =
      (Submodule.span (ZMod q) (Set.range fun b : ι => fun a : ι => (Γ a b : ZMod q)) : Set (ι → ZMod q)) := by
    have := Matrix.range_mulVecLin (Γ.map (Int.castRingHom (ZMod q)))
    have h3 : (LinearMap.range (Γ.map (Int.castRingHom (ZMod q))).mulVecLin : Set (ι → ZMod q))
        = Set.range (Γ.map (Int.castRingHom (ZMod q))).mulVec := by
      ext y; simp [LinearMap.mem_range]
    rw [← h3, this]
    rfl
  rw [← Set.range_eq_univ, hr, Submodule.coe_eq_univ]
end detlink

/-! ## Theorem 21: arithmetic given the output of (a) -/
section thm21

/-- Lemma 12: the norm of `z` is at most `τ` times the Euclidean norm of the
coefficient vector in the power basis. The two norms are abstract functions on `R^m`. -/
def Lemma12 {R : Type*} {m : ℕ} (nrm cnrm : (Fin m → R) → ℝ) (τ : ℝ) : Prop :=
  ∀ z, nrm z ≤ τ * cnrm z

/-- Theorem 21(b): an oracle answering with coefficient norm at most `β` answers with norm at most
`β'`, where `β'^2` is the least integer `≥ t β^2` and `t ≥ τ^2`. -/
theorem thm21b {R : Type*} {m : ℕ} (nrm cnrm : (Fin m → R) → ℝ) {τ t β β' : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : Lemma12 nrm cnrm τ) (ht : τ ^ 2 ≤ t) (hβ0 : 0 ≤ β) (hβ' : 0 ≤ β')
    (hb : β' ^ 2 = (⌈t * β ^ 2⌉ : ℝ)) :
    τ * β ≤ β' ∧ ∀ z, cnrm z ≤ β → nrm z ≤ β' := by
  have h1 : τ * β ≤ β' := by
    rw [← pow_le_pow_iff_left₀ (by positivity) hβ' (two_ne_zero)]
    rw [hb, mul_pow]
    calc τ ^ 2 * β ^ 2 ≤ t * β ^ 2 := by gcongr
      _ ≤ _ := Int.le_ceil _
  refine ⟨h1, fun z hz => ?_⟩
  calc nrm z ≤ τ * cnrm z := hτ z
    _ ≤ τ * β := by gcongr
    _ ≤ β' := h1

/-- Theorem 21(a), output property for a module lattice `ΛF` in a space `F` of dimension `D`:
if `q` is large enough, there are linearly independent lattice vectors, ordered by norm, such that every
nonzero sublattice lies in the span of those of norm at most `C β D^{1/2} η_ε(L')`, `ε = (δ/(D m))^C`.
(The running time, the success probability and the filtration by minima are not formalized.) -/
def Thm21aOut {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ΛF : Submodule ℤ F)
    (ηF : ℝ → Submodule ℤ F → ℝ) (C β δ : ℝ) (D m : ℕ) (q : ℝ) : Prop :=
  C * β * Real.sqrt D * Real.log D ≤ q →
    ∃ v : Fin D → F, LinearIndependent ℝ v ∧ (∀ i, v i ∈ ΛF) ∧ Monotone (fun i => ‖v i‖) ∧
      CoverProp (ηF ((δ / (D * m)) ^ C)) (C * β * Real.sqrt D) ΛF v

/-- Theorem 21(c), the projection and arithmetic steps: from the output of (a) for the lattice
`ΛF ≅ Λ^4` (rank `4nd`, constant `C'`) to the output for `Λ` with `C ≥ 6C'` and the factor `4C`. -/
theorem thm21c {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (π : F →ₗ[ℝ] E) (ι : E →ₗ[ℝ] F) (hπι : ∀ x, π (ι x) = x) (hπ : ∀ x, ‖π x‖ ≤ ‖x‖)
    (Λ : Submodule ℤ E) (ΛF : Submodule ℤ F) (hιΛ : ∀ x ∈ Λ, ι x ∈ ΛF) (hπΛ : ∀ x ∈ ΛF, π x ∈ Λ)
    (ηE : ℝ → Submodule ℤ E → ℝ) (ηF : ℝ → Submodule ℤ F → ℝ)
    (hη : ∀ ε, ∀ L' ≤ Λ, ηF ε (L'.map (ι.toAddMonoidHom.toIntLinearMap)) = ηE ε L')
    (hanti : ∀ ε ε', ε ≤ ε' → ∀ L', ηE ε' L' ≤ ηE ε L') (hnn : ∀ ε L', 0 ≤ ηE ε L')
    {C C' β δ q : ℝ} {m : ℕ} (hC' : 0 < C') (hCC : 6 * C' ≤ C) (hβ : 1 ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hm : 1 ≤ m)
    (hnd : 2 ≤ Module.finrank ℝ E) (hF : Module.finrank ℝ F = 4 * Module.finrank ℝ E)
    (hq : C * β * Real.sqrt (Module.finrank ℝ E) * Real.log (Module.finrank ℝ E) ≤ q)
    (ha : Thm21aOut ΛF ηF C' β δ (4 * Module.finrank ℝ E) m q) :
    ∃ v : Fin (Module.finrank ℝ E) → E, LinearIndependent ℝ v ∧ (∀ j, v j ∈ Λ) ∧
      CoverProp (ηE ((δ / (Module.finrank ℝ E * m)) ^ C)) (4 * C * β * Real.sqrt (Module.finrank ℝ E)) Λ v := by
  set nd := Module.finrank ℝ E with hnd'
  have hx : (2:ℝ) ≤ nd := by exact_mod_cast hnd
  have hq4 : C' * β * Real.sqrt ((4 * nd : ℕ)) * Real.log ((4 * nd : ℕ)) ≤ q := by
    have := q_bound_four hC'.le hCC (by linarith) hx hq
    simpa using this
  obtain ⟨v', hli, hv'Λ, hsort, hcov⟩ := ha hq4
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hε : ((δ / (nd * m)) ^ C) ≤ ((δ / ((4 * nd : ℕ) * m)) ^ C') := by
    have := eps_mono hC' hCC hδ0 hδ1 (x := (nd : ℝ) * m) (by nlinarith)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range fun i => π (v' i)) := by
    haveI : Nonempty (Fin (4 * nd)) := ⟨⟨0, by omega⟩⟩
    have h1 : Submodule.span ℝ (Set.range v') = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp [hF])
    intro y _
    have hy : ι y ∈ Submodule.span ℝ (Set.range v') := by rw [h1]; trivial
    have := Submodule.apply_mem_span_image_of_mem_span π hy
    rw [← Set.range_comp] at this
    simpa [Function.comp_def, hπι] using this
  have hK : C' * β * Real.sqrt ((4 * nd : ℕ)) ≤ 4 * C * β * Real.sqrt nd := by
    have hs : Real.sqrt ((4 * nd : ℕ)) = 2 * Real.sqrt nd := by
      push_cast; exact sqrt_four_mul (by linarith)
    rw [hs]
    have : 0 ≤ Real.sqrt nd := Real.sqrt_nonneg _
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ β) this]
  refine cover_project π ι hπι hπ Λ ΛF hιΛ hπΛ (ηF ((δ / ((4 * nd : ℕ) * m)) ^ C'))
    (ηE ((δ / ((4 * nd : ℕ) * m)) ^ C')) (ηE ((δ / (nd * m)) ^ C)) (hη _) (hanti _ _ hε)
    (hnn _) (by positivity) hK v' hv'Λ hsort hspan hcov
end thm21

/-! ## Main statements -/

/-- **Lemma 23** (R-linear dilations): `Dil_a = Id + H_a` commutes with `ζ`, satisfies
`‖y‖ ≤ ‖Dil_a y‖ ≤ 2‖y‖` (squared form), has `tr(P H_a) = ‖P a‖²/‖a‖²` for a projection `P` onto an
invariant subspace, the compression of `Dil_a` to such a subspace has determinant at least
`1 + ‖P a‖²/‖a‖²`, and `‖Dil_a w‖² ≤ (1 + 3θ²)‖w‖²` on an invariant set `W` on which
`|⟨a,w⟩| ≤ θ ‖a‖ ‖w‖`. Here `ζ` is orthogonal with `ζ^c = 1`. -/
theorem lemma23 {N c : ℕ} {ζ : Matrix (Fin N) (Fin N) ℝ} {a : Fin N → ℝ}
    (hζ : ζᵀ * ζ = 1) (hpow : ζ ^ c = 1) (hc : 0 < c) (ha : a ≠ 0) :
    (ζ * Dil c ζ a = Dil c ζ a * ζ) ∧
    (∀ y, nsq y ≤ nsq (Dil c ζ a *ᵥ y) ∧ nsq (Dil c ζ a *ᵥ y) ≤ 4 * nsq y) ∧
    (∀ P : Matrix (Fin N) (Fin N) ℝ, Pᵀ = P → P * P = P → P * ζ = ζ * P →
      trace (P * Hmat c ζ a) = nsq (P *ᵥ a) / nsq a) ∧
    (∀ {r : ℕ} (Q : Matrix (Fin N) (Fin r) ℝ), Qᵀ * Q = 1 → (Q * Qᵀ) * ζ = ζ * (Q * Qᵀ) →
      1 + nsq ((Q * Qᵀ) *ᵥ a) / nsq a ≤ det (Qᵀ * Dil c ζ a * Q)) ∧
    (∀ (W : Set (Fin N → ℝ)) (θ : ℝ), (∀ w ∈ W, ζ *ᵥ w ∈ W) →
      (∀ w ∈ W, (a ⬝ᵥ w) ^ 2 ≤ θ ^ 2 * nsq a * nsq w) →
      ∀ w ∈ W, nsq (Dil c ζ a *ᵥ w) ≤ (1 + 3 * θ ^ 2) * nsq w) := by
  refine ⟨?_, fun y => dil_norm_bounds hζ hc ha y, fun P hPs hPi hPc => trace_P_H hζ hc ha hPs hPi hPc,
    fun Q hQ hPc => dil_det_ge hζ hc ha Q hQ hPc, fun W θ hW hθ w hw => dil_invariant_bound hζ hpow hc ha hW hθ hw⟩
  unfold Dil
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Hmat_comm hζ hpow hc]

/-- Non-vacuity of Lemma 23: `c = 4`, `ζ` a rotation by a right angle in the plane, `a = (1,0)`; the
dilation is not the identity (`‖Dil_a a‖² = 9/4 ‖a‖²`), so the conclusion is a real constraint. -/
theorem lemma23_nonvacuous :
    ∃ (ζ : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ), ζᵀ * ζ = 1 ∧ ζ ^ 4 = 1 ∧ a ≠ 0 ∧
      nsq (Dil 4 ζ a *ᵥ a) = 9 / 4 * nsq a := by
  refine ⟨!![0, -1; 1, 0], ![1, 0], ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h; have := congrFun h 0; simp at this
  · simp [Dil, Hmat, nsq, Finset.sum_range_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec,
      Matrix.add_mulVec, Matrix.mulVec, dotProduct]
    norm_num

open Classical in
/-- **Lemma 22** (generators modulo `q`), for a finite commutative ring `A = R_q` and a finite free
`A`-module `V = M/qM` of rank `k` (freeness is the hypothesis `e`). (a) a uniform `k`-tuple of `V`
generates `V` with the probability that a uniform matrix of `A^{k×k}` is invertible, hence (Lemma 13(b),
hypothesis `h13`) with probability at least `bound`; (b) a generating tuple gives an isomorphism
`A^k → V`, `c ↦ ∑ c_i g_i`. -/
theorem lemma22 {A V : Type*} [CommRing A] [Fintype A] [AddCommGroup V] [Module A V] [Fintype V]
    {k : ℕ} (e : V ≃ₗ[A] (Fin k → A)) (bound : ℝ) (h13 : Lemma13b A k bound) :
    (univ.filter fun g : Fin k → V => Generates (A := A) g).card * Fintype.card A ^ (k * k)
      = (univ.filter fun G : Matrix (Fin k) (Fin k) A => IsUnit G.det).card * Fintype.card V ^ k ∧
    bound ≤ ((univ.filter fun g : Fin k → V => Generates (A := A) g).card : ℝ)
      / (Fintype.card V : ℝ) ^ k ∧
    ∀ g : Fin k → V, Generates (A := A) g → Function.Bijective (Fintype.linearCombination A g : (Fin k → A) →ₗ[A] V) :=
  ⟨lemma22a_count e, lemma22a_prob e bound h13, fun g hg => lemma22b_iso e g hg⟩

open Classical in
/-- Non-vacuity of Lemma 22: `A = ℤ/2`, `V = A`, `k = 1`: the tuple `(1)` generates, and the
invertible proportion is `1/2`. -/
theorem lemma22_nonvacuous :
    ∃ (e : (ZMod 2) ≃ₗ[ZMod 2] (Fin 1 → ZMod 2)), Lemma13b (ZMod 2) 1 (1 / 2) ∧
      Generates (A := ZMod 2) (fun _ : Fin 1 => (1 : ZMod 2)) := by
  refine ⟨(LinearEquiv.funUnique (Fin 1) (ZMod 2) (ZMod 2)).symm, ?_, ?_⟩
  · unfold Lemma13b
    have h1 : (univ.filter fun G : Matrix (Fin 1) (Fin 1) (ZMod 2) => IsUnit G.det) = {1} := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [Matrix.det_unique]
      have hu : ∀ x : ZMod 2, IsUnit x ↔ x = 1 := by decide
      rw [hu]
      constructor
      · intro h; ext i j; fin_cases i; fin_cases j; simpa using h
      · rintro rfl; simp
    have h2 : (univ.filter fun G : Matrix (Fin 1) (Fin 1) (ZMod 2) => IsUnit G.det).card = 1 := by
      rw [h1]; rfl
    have key : (1:ℝ) / 2 ≤ ((1:ℕ):ℝ) / (Fintype.card (ZMod 2) : ℝ) ^ (1 * 1) := by
      norm_num [ZMod.card]
    convert key using 3
    convert h2
  · unfold Generates
    rw [eq_top_iff]
    intro x _
    have : x = x • (1 : ZMod 2) := by simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- **Lemma 24** (the action of `R`). `ζ` orthogonal with `Φ_c(ζ) = 0`, `y = p(ζ_c)`, `z = (z_i)`.
(a) `M(ȳ) = M(y)ᵀ` and `‖M(y)‖² ≤ ∑_σ |σ(y)|² = n ‖y‖²` (and `‖ȳ‖ = ‖y‖`);
(b) `Σ_z = M(∑ z_i z̄_i)` is symmetric, positive semidefinite, bounded by `n‖z‖²`, with trace `k' n ‖z‖²`
on the span of a module lattice of rank `k'` (the classical trace formula is the hypothesis
`TraceFormula`); (c) `‖X z‖² ≤ n ‖z‖² ‖X‖_F²`. Here `n ‖z‖² = ∑_i sigmaSq c z_i`. -/
theorem lemma24 {N c : ℕ} (hc : 0 < c) {ζ : Matrix (Fin N) (Fin N) ℝ} (hζ : ζᵀ * ζ = 1)
    (hΦ : aeval ζ (cyclotomic c ℝ) = 0) :
    (∀ p : ℝ[X], aeval ζ (conjPoly c p) = (aeval ζ p)ᵀ ∧ sigmaSq c (conjPoly c p) = sigmaSq c p ∧
      ∀ x, nsq (aeval ζ p *ᵥ x) ≤ sigmaSq c p * nsq x) ∧
    (∀ {m : ℕ} (z : Fin m → ℝ[X]),
      Sigma ζ z = aeval ζ (∑ i, z i * conjPoly c (z i)) ∧ (Sigma ζ z)ᵀ = Sigma ζ z ∧
      (∀ x, 0 ≤ x ⬝ᵥ (Sigma ζ z *ᵥ x)) ∧
      (∀ x, x ⬝ᵥ (Sigma ζ z *ᵥ x) ≤ (∑ i, sigmaSq c (z i)) * nsq x) ∧
      (∀ (k' : ℕ) (P : Matrix (Fin N) (Fin N) ℝ), TraceFormula c k' ζ P →
        trace (P * Sigma ζ z) = k' * ∑ i, sigmaSq c (z i))) ∧
    (∀ {m : ℕ} (z : Fin m → ℝ[X]) (X : Fin m → (Fin N → ℝ)),
      nsq (∑ i, aeval ζ (z i) *ᵥ X i) ≤ (∑ i, sigmaSq c (z i)) * ∑ i, nsq (X i)) :=
  ⟨fun p => ⟨lemma24a_transpose hc hζ hΦ p, sigmaSq_conj hc p, lemma24a_opnorm' hc hζ hΦ p⟩,
   fun z => ⟨lemma24b_eq hc hζ hΦ z, lemma24b_symm ζ z, lemma24b_psd ζ z, lemma24b_norm hc hζ hΦ z,
     fun k' P hT => lemma24b_trace hc hζ hΦ hT z⟩,
   fun z X => lemma24c hc hζ hΦ z X⟩

lemma cyclotomic_four_real : cyclotomic 4 ℝ = X ^ 2 + 1 := by
  have := cyclotomic_prime_pow_eq_geom_sum (R := ℝ) (n := 1) Nat.prime_two
  simpa [Finset.sum_range_succ, add_comm] using this

/-- Non-vacuity of Lemma 24: `c = 4`, `ζ` the rotation by a right angle. -/
theorem lemma24_hyp_nonvacuous :
    ∃ ζ : Matrix (Fin 2) (Fin 2) ℝ, ζᵀ * ζ = 1 ∧ aeval ζ (cyclotomic 4 ℝ) = 0 ∧
      sigmaSq 4 (X : ℝ[X]) = 2 := by
  refine ⟨!![0, -1; 1, 0], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [cyclotomic_four_real]
    simp only [map_add, map_pow, aeval_X, map_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · have hI : Complex.I ∈ primitiveRoots 4 ℂ := (mem_primitiveRoots (by norm_num)).mpr Complex.isPrimitiveRoot_I
    have hmI : -Complex.I ∈ primitiveRoots 4 ℂ :=
      (mem_primitiveRoots (by norm_num)).mpr Complex.isPrimitiveRoot_neg_I
    have hcard : (primitiveRoots 4 ℂ).card = 2 := by
      rw [Complex.card_primitiveRoots]; decide
    have hne : (Complex.I : ℂ) ≠ -Complex.I := by
      intro h; have := congrArg Complex.im h; simp at this; norm_num at this
    have : primitiveRoots 4 ℂ = {Complex.I, -Complex.I} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard, Finset.card_pair hne])
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    unfold sigmaSq
    rw [this, Finset.sum_pair hne]
    simp
    norm_num

lemma rot_pow_four : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

lemma rot_trace_pow (k : ℕ) :
    trace ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ k) = (Complex.I ^ k).re + ((-Complex.I) ^ k).re := by
  have h4 : ∀ k, (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ k
      = (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ (k % 4) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, rot_pow_four, one_pow, mul_one]
  have hI : ∀ k, (Complex.I ^ k) = Complex.I ^ (k % 4) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
  have hmI : ∀ k, ((-Complex.I) ^ k) = (-Complex.I) ^ (k % 4) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, show (-Complex.I) ^ 4 = 1 by rw [Even.neg_pow (by decide), Complex.I_pow_four], one_pow, mul_one]
  rw [h4, hI, hmI]
  have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (k % 4) <;> simp [pow_succ, trace_fin_two] <;> norm_num

/-- Non-vacuity of the trace formula (classical hypothesis of Lemma 24(b)): `c = 4`, `k' = 1`, `P = 1`. -/
theorem traceFormula_four : TraceFormula 4 1 (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
  have hI : Complex.I ∈ primitiveRoots 4 ℂ := (mem_primitiveRoots (by norm_num)).mpr Complex.isPrimitiveRoot_I
  have hmI : -Complex.I ∈ primitiveRoots 4 ℂ := (mem_primitiveRoots (by norm_num)).mpr Complex.isPrimitiveRoot_neg_I
  have hcard : (primitiveRoots 4 ℂ).card = 2 := by rw [Complex.card_primitiveRoots]; decide
  have hne : (Complex.I : ℂ) ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h; simp at this; norm_num at this
  have hset : primitiveRoots 4 ℂ = {Complex.I, -Complex.I} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard, Finset.card_pair hne])
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  intro p
  rw [hset, Finset.sum_pair hne, Matrix.one_mul]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, trace_add, hp, hq]
    simp only [map_add, Complex.add_re, Nat.cast_one, one_mul]
    ring
  | monomial k a =>
    simp only [aeval_monomial, ← Algebra.smul_def, trace_smul, rot_trace_pow, smul_eq_mul]
    simp [Complex.mul_re, Complex.ofReal_re]
    ring

/-- Non-vacuity of Theorem 21(b): the oracle-transfer hypotheses can hold and `β'` can be a strict
enlargement of `β`. -/
theorem thm21b_nonvacuous :
    ∃ (nrm cnrm : (Fin 1 → ℝ) → ℝ) (τ t β β' : ℝ), 0 ≤ τ ∧ Lemma12 nrm cnrm τ ∧ τ ^ 2 ≤ t ∧ 0 ≤ β ∧ 0 ≤ β' ∧
      β' ^ 2 = (⌈t * β ^ 2⌉ : ℝ) ∧ β < β' := by
  refine ⟨fun z => 2 * |z 0|, fun z => |z 0|, 2, 4, 1, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | norm_num | skip
  · intro z; norm_num [Lemma12]

/-- Non-vacuity of the real-number part of Theorem 21(c): the constants can be chosen. -/
theorem thm21c_numbers_nonvacuous :
    ∃ (C C' β δ : ℝ) (m nd : ℕ), 0 < C' ∧ 6 * C' ≤ C ∧ 1 ≤ β ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ m ∧ 2 ≤ nd ∧
      (δ / (nd * m)) ^ C ≤ (δ / ((4 * nd : ℕ) * m)) ^ C' ∧
      C' * β * Real.sqrt ((4 * nd : ℕ)) * Real.log ((4 * nd : ℕ)) ≤ C * β * Real.sqrt nd * Real.log nd := by
  refine ⟨6, 1, 1, 1, 1, 2, by norm_num, by norm_num, le_refl _, by norm_num, le_refl _, le_refl _, le_refl _, ?_, ?_⟩
  · norm_num [← Real.rpow_natCast]
  · have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8:ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h8' : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    norm_num [h8, h8']
    nlinarith [Real.sqrt_nonneg 2, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

/-- Non-vacuity of the projection step: `E = ℝ`, `F = ℝ²` (sup norm). -/
theorem cover_project_nonvacuous :
    ∃ v : Fin (Module.finrank ℝ ℝ) → ℝ, LinearIndependent ℝ v ∧ (∀ j, v j ∈ (⊤ : Submodule ℤ ℝ)) ∧
      CoverProp (fun L' : Submodule ℤ ℝ => (1 : ℝ)) 1 (⊤ : Submodule ℤ ℝ) v := by
  refine cover_project (E := ℝ) (F := ℝ × ℝ) (LinearMap.fst ℝ ℝ ℝ) (LinearMap.inl ℝ ℝ ℝ)
    (fun x => rfl) (fun x => norm_fst_le x) ⊤ ⊤ (fun _ _ => trivial) (fun _ _ => trivial)
    (fun L' => (1 : ℝ)) (fun L' => (1 : ℝ)) (fun L' => (1 : ℝ)) (fun _ _ => rfl) (fun _ => le_rfl)
    (fun _ => zero_le_one) zero_le_one le_rfl ![((1:ℝ), (0:ℝ)), ((0:ℝ), (1:ℝ))] (fun _ => trivial) ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Prod.norm_def]
  · intro y _
    refine Submodule.mem_span.mpr fun p hp => ?_
    have : (fun i => (LinearMap.fst ℝ ℝ ℝ) (![((1:ℝ), (0:ℝ)), ((0:ℝ), (1:ℝ))] i)) 0 = 1 := rfl
    have h1 : (1 : ℝ) ∈ p := hp ⟨0, this⟩
    have : y = y • (1 : ℝ) := by simp
    rw [this]; exact p.smul_mem _ h1
  · intro L' _ _ x _
    refine Submodule.mem_span.mpr fun p hp => ?_
    have h1 : ((1:ℝ), (0:ℝ)) ∈ p := hp ⟨0, rfl, by simp [Prod.norm_def]⟩
    have h2 : ((0:ℝ), (1:ℝ)) ∈ p := hp ⟨1, rfl, by simp [Prod.norm_def]⟩
    have : x = x.1 • ((1:ℝ), (0:ℝ)) + x.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
    rw [this]; exact p.add_mem (p.smul_mem _ h1) (p.smul_mem _ h2)

end CycF

#print axioms CycF.lemma23
#print axioms CycF.lemma23_nonvacuous
#print axioms CycF.lemma24
#print axioms CycF.lemma24_hyp_nonvacuous
#print axioms CycF.traceFormula_four
#print axioms CycF.lemma22
#print axioms CycF.lemma22_nonvacuous
#print axioms CycF.isCoprime_det_iff
#print axioms CycF.lemma25
#print axioms CycF.lemma25_nonvacuous
#print axioms CycF.thm21b
#print axioms CycF.thm21b_nonvacuous
#print axioms CycF.thm21c
#print axioms CycF.thm21c_numbers_nonvacuous
#print axioms CycF.cover_project_nonvacuous
