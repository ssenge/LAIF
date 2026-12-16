import Mathlib
import LegA
import LegendreRecon.Quadric
/-! One run of Theorem 3 (n even): distribution of k, line states, peak probabilities -/


/-
Statements (all proved below; N = number of x with f(x) /= 0; q = |F|; n even)
  Setting: chi quadratic, psi primitive, 2 /= 0, A symmetric invertible, D /= 0, f(x) = (x+s)^T A (x+s) - D,
  Qstar(k) = k^T A^-1 k, R(k) = sum_{y^2 = D Qstar(k)} psi(y), F(k) = sum_x chi(f x) psi(k.x).
  normSq_fourier        |F(k)|^2 = q^n |R(k)|^2                         (from LegA (star), |G|^2 = q)
  parseval, normN_eq_nzCount   sum_k |R(k)|^2 = N                        (Parseval)
  normN_ge              N >= q^n - 2 q^n / q                             (Schwartz-Zippel, Mathlib)
  probK_eq_fourier      P(k) = |R(k)|^2/N = |F(k)|^2/(q^n N)
  probK_le, probK_le_explicit   P(k) <= 4/N <= 4/(q^n - 2 q^n/q)
  probK_zero, probK_isotropic, probK_nonsquare    P(0) = 1/N, P(k) = 1/N if Qstar k = 0, P(k) = 0 if D Qstar k nonsquare
  lineCoef_two, lineCoef_isotropic, lineCoef_nonsquare   amplitudes on the line k = l k0
  line_two_roots        norm^2 2(q-2); P(w = +-r - k0.s) = (q-2)/(2q); other w total 2/q; peaks solve (w+k0.s)^2 = D Qstar k0
  line_two_roots_amp    peak amplitude (q-2)/sqrt(2q(q-2))
  line_isotropic        norm^2 q-1; P(w = -k0.s) = (q-1)/q; amplitude (q-1)/sqrt(q(q-1))
  peak_equation_holds   w^2 + 2 w (k0.s) + k0^T M k0 = 0 with M = s s^T - D A^-1
  content_hypotheses, content_N_can_fail, lineFT_peak_fails_equal   non-vacuity
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

namespace LegB

open Finset Matrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Definitions (the exact distributions of one run, NOTES D4) -/

/-- `Q*(k) = kᵀ A⁻¹ k`. -/
def Qstar {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (k : Fin n → F) : F := k ⬝ᵥ (A⁻¹ *ᵥ k)

/-- `f(x) = (x+s)ᵀ A (x+s) - D`. -/
def fval {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F) (x : Fin n → F) : F :=
  ((x + s) ⬝ᵥ (A *ᵥ (x + s))) - D

/-- `R(k) = Σ_{y² = D Q*(k)} ψ(y)`. -/
def Rk {n : ℕ} (ψ : AddChar F ℂ) (A : Matrix (Fin n) (Fin n) F) (D : F) (k : Fin n → F) : ℂ :=
  ∑ y ∈ univ.filter (fun y : F => y ^ 2 = D * Qstar A k), ψ y

/-- Fourier coefficient `F(k) = Σ_x χ(f(x)) ψ(k·x)` of the state `χ(f)`. -/
def Fcoef {n : ℕ} (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F)
    (D : F) (k : Fin n → F) : ℂ :=
  ∑ x : Fin n → F, χ (fval A s D x) * ψ (k ⬝ᵥ x)

/-- `N = Σ_k |R(k)|²`, the normalisation of the distribution of `k`. -/
noncomputable def normN {n : ℕ} (ψ : AddChar F ℂ) (A : Matrix (Fin n) (Fin n) F) (D : F) : ℝ :=
  ∑ k : Fin n → F, Complex.normSq (Rk ψ A D k)

/-- `P(k) = |R(k)|² / N`, the probability of measuring `k` in step (2) of one run. -/
noncomputable def probK {n : ℕ} (ψ : AddChar F ℂ) (A : Matrix (Fin n) (Fin n) F) (D : F) (k : Fin n → F) : ℝ :=
  Complex.normSq (Rk ψ A D k) / normN ψ A D

/-! ### Elementary facts -/

theorem normSq_psi (ψ : AddChar F ℂ) (a : F) : Complex.normSq (ψ a) = 1 := by
  rw [← Complex.sq_norm, AddChar.norm_apply]; norm_num

theorem card_pos_real : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos

/-- Number of square roots is at most two. -/
theorem card_sqrt_le_two (c : F) : (univ.filter (fun y : F => y ^ 2 = c)).card ≤ 2 := by
  by_cases h : ∃ y0 : F, y0 ^ 2 = c
  · obtain ⟨y0, hy0⟩ := h
    have : univ.filter (fun y : F => y ^ 2 = c) ⊆ {y0, -y0} := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      have : y ^ 2 = y0 ^ 2 := by rw [hy, hy0]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h <;> simp [h]
    exact (card_le_card this).trans (card_le_two)
  · push Not at h
    have : univ.filter (fun y : F => y ^ 2 = c) = ∅ := by
      ext y; simp [h y]
    simp [this]

theorem normSq_Rk_le (ψ : AddChar F ℂ) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (D : F) (k : Fin n → F) :
    Complex.normSq (Rk ψ A D k) ≤ 4 := by
  have h1 : ‖Rk ψ A D k‖ ≤ 2 := by
    unfold Rk
    calc ‖∑ y ∈ univ.filter (fun y : F => y ^ 2 = D * Qstar A k), ψ y‖
        ≤ ∑ y ∈ univ.filter (fun y : F => y ^ 2 = D * Qstar A k), ‖ψ y‖ := norm_sum_le _ _
      _ = (univ.filter (fun y : F => y ^ 2 = D * Qstar A k)).card := by
          simp [AddChar.norm_apply]
      _ ≤ 2 := by exact_mod_cast card_sqrt_le_two (F := F) (D * Qstar A k)
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg (Rk ψ A D k)]


section Fourier

variable (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
  (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
  (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (s : Fin n → F)

include hχ hq hψ h2 hn hA hdet hD in
/-- (D3) `|F(k)|² = qⁿ |R(k)|²`, from the dual formula `(star)` and `|G|² = q`. -/
theorem normSq_fourier (k : Fin n → F) :
    Complex.normSq (Fcoef χ ψ A s D k) = (Fintype.card F : ℝ) ^ n * Complex.normSq (Rk ψ A D k) := by
  have h := LegA.fourier_formula_general χ hχ hq ψ hψ h2 hn A hA hdet hD s k
  have h' := congrArg Complex.normSq h
  have hDA : D * A.det ≠ 0 := mul_ne_zero hD hdet.ne_zero
  have hc : (0 : ℝ) < Fintype.card F := card_pos_real
  simp only [Complex.normSq_mul, map_pow, Complex.normSq_natCast, normSq_psi,
    LegendreRecon.normSq_gaussSum χ hχ ψ hψ, LegendreRecon.normSq_char χ hDA, mul_one] at h'
  have e : ((Fintype.card F : ℝ) ^ (n + 2)) * Complex.normSq (Fcoef χ ψ A s D k) =
      (Fintype.card F : ℝ) ^ (n + 2) * ((Fintype.card F : ℝ) ^ n * Complex.normSq (Rk ψ A D k)) := by
    have h'' : ((Fintype.card F : ℝ) * Fintype.card F) ^ (n + 1) * Complex.normSq (Rk ψ A D k) =
        (Fintype.card F : ℝ) ^ (n + 2) * Complex.normSq (Fcoef χ ψ A s D k) := h'
    linear_combination (-1 : ℝ) * h''
  exact mul_left_cancel₀ (pow_pos hc _).ne' e

include hψ in
/-- Parseval on `F^n` for the transform `g ↦ Σ_x g(x) ψ(k·x)`. -/
theorem parseval (g : (Fin n → F) → ℂ) :
    ∑ k : Fin n → F, Complex.normSq (∑ x : Fin n → F, g x * ψ (k ⬝ᵥ x)) =
      (Fintype.card F : ℝ) ^ n * ∑ x : Fin n → F, Complex.normSq (g x) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  have key : ∀ k : Fin n → F, (Complex.normSq (∑ x : Fin n → F, g x * ψ (k ⬝ᵥ x)) : ℂ) =
      ∑ x, ∑ x', g x * (starRingEnd ℂ) (g x') * ψ (∑ i, (x - x') i * k i) := by
    intro k
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
    simp only [map_mul]
    rw [← AddChar.map_neg_eq_conj]
    have : ψ (∑ i, (x - x') i * k i) = ψ (k ⬝ᵥ x) * ψ (-(k ⬝ᵥ x')) := by
      rw [← AddChar.map_add_eq_mul]; congr 1
      simp only [dotProduct, Pi.sub_apply, sub_mul, sum_sub_distrib]
      simp only [mul_comm, sub_eq_add_neg]
    rw [this]; ring
  rw [sum_congr rfl fun k _ => key k]
  have step : ∀ x x' : Fin n → F, ∑ k : Fin n → F, g x * (starRingEnd ℂ) (g x') * ψ (∑ i, (x - x') i * k i) =
      if x = x' then (Fintype.card F : ℂ) ^ n * (g x * (starRingEnd ℂ) (g x')) else 0 := by
    intro x x'
    rw [← mul_sum, LegendreRecon.sum_psi_dot ψ hψ]
    by_cases h : x = x' <;> simp [h, sub_eq_zero, mul_comm]
  calc ∑ k : Fin n → F, ∑ x, ∑ x', g x * (starRingEnd ℂ) (g x') * ψ (∑ i, (x - x') i * k i)
      = ∑ x, ∑ x', ∑ k : Fin n → F, g x * (starRingEnd ℂ) (g x') * ψ (∑ i, (x - x') i * k i) := by
        rw [sum_comm]; refine sum_congr rfl fun x _ => ?_; rw [sum_comm]
    _ = ∑ x, (Fintype.card F : ℂ) ^ n * (g x * (starRingEnd ℂ) (g x)) := by
        refine sum_congr rfl fun x _ => ?_
        simp_rw [step]
        simp
    _ = _ := by
        rw [← mul_sum]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [Complex.mul_conj]

/-- Number of `x` with `f(x) ≠ 0`. -/
def nzCount {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F) : ℕ :=
  (univ.filter fun x : Fin n → F => fval A s D x ≠ 0).card

theorem normSq_chi_eq (χ : MulChar F ℂ) (u : F) :
    Complex.normSq (χ u) = if u = 0 then 0 else 1 := by
  by_cases h : u = 0
  · simp [h, MulChar.map_zero]
  · simp [h, LegendreRecon.normSq_char χ h]

include hχ hq hψ h2 hn hA hdet hD in
/-- (D4 (2)) `N = Σ_k |R(k)|² = #{x : f(x) ≠ 0}` (Parseval). -/
theorem normN_eq_nzCount : normN ψ A D = nzCount A s D := by
  have hc : (0 : ℝ) < Fintype.card F := card_pos_real
  have h1 : ∑ k, Complex.normSq (Fcoef χ ψ A s D k) = (Fintype.card F : ℝ) ^ n * normN ψ A D := by
    unfold normN; rw [mul_sum]
    exact sum_congr rfl fun k _ => normSq_fourier χ hχ hq ψ hψ h2 hn A hA hdet hD s k
  have h2' : ∑ k, Complex.normSq (Fcoef χ ψ A s D k) = (Fintype.card F : ℝ) ^ n * nzCount A s D := by
    have := parseval ψ hψ (n := n) (fun x => χ (fval A s D x))
    unfold Fcoef
    rw [this]
    congr 1
    simp_rw [normSq_chi_eq]
    unfold nzCount
    rw [Finset.card_filter, Nat.cast_sum]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp_all
  exact mul_left_cancel₀ (pow_pos hc n).ne' (h1.symm.trans h2')

theorem Rk_zero (ψ : AddChar F ℂ) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (D : F) :
    Rk ψ A D 0 = 1 := by
  unfold Rk Qstar
  simp [Finset.filter_eq']

/-- The polynomial `f` over `F` in `n` variables. -/
def fpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F) : MvPolynomial (Fin n) F :=
  ∑ i, ∑ j, MvPolynomial.C (A i j) * (MvPolynomial.X i + MvPolynomial.C (s i)) *
      (MvPolynomial.X j + MvPolynomial.C (s j)) - MvPolynomial.C D

theorem eval_fpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F) (x : Fin n → F) :
    MvPolynomial.eval x (fpoly A s D) = fval A s D x := by
  simp only [fpoly, fval, map_sub, map_sum, map_mul, MvPolynomial.eval_C, map_add, MvPolynomial.eval_X,
    dotProduct, mulVec, Pi.add_apply]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem totalDegree_fpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F) :
    (fpoly A s D).totalDegree ≤ 2 := by
  have hl : ∀ i, (MvPolynomial.X i + MvPolynomial.C (s i) : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
    intro i
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · simp
  unfold fpoly
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h3 : (MvPolynomial.C (A i j) * (MvPolynomial.X i + MvPolynomial.C (s i)) :
      MvPolynomial (Fin n) F).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hl i)
  have := hl j
  omega

theorem one_le_normN (ψ : AddChar F ℂ) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (D : F) :
    1 ≤ normN ψ A D := by
  unfold normN
  have := single_le_sum (f := fun k : Fin n → F => Complex.normSq (Rk ψ A D k))
    (fun k _ => Complex.normSq_nonneg _) (mem_univ 0)
  simpa [Rk_zero] using this

/-- Schwartz-Zippel for the degree two polynomial `f`: at most `2 q^(n-1)` zeros (Mathlib). -/
theorem card_zeros_le {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (s : Fin n → F) (D : F)
    (hp : fpoly A s D ≠ 0) :
    ((univ.filter fun x : Fin n → F => fval A s D x = 0).card : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ n / Fintype.card F := by
  have h := MvPolynomial.schwartz_zippel_totalDegree hp (univ : Finset F)
  have hc : (0 : ℝ) < Fintype.card F := card_pos_real
  have e : (Fintype.piFinset fun _ : Fin n => (univ : Finset F)) = univ := by
    ext x; simp
  rw [e] at h
  have h' : ((univ.filter fun x : Fin n → F => MvPolynomial.eval x (fpoly A s D) = 0).card : ℝ) /
      (Fintype.card F : ℝ) ^ n ≤ ((fpoly A s D).totalDegree : ℝ) / Fintype.card F := by
    have := (NNRat.cast_le (K := ℝ)).mpr h
    simpa [card_univ] using this
  simp_rw [eval_fpoly] at h'
  have hd : ((fpoly A s D).totalDegree : ℝ) ≤ 2 := by exact_mod_cast totalDegree_fpoly A s D
  rw [div_le_iff₀ (pow_pos hc n)] at h'
  calc _ ≤ ((fpoly A s D).totalDegree : ℝ) / Fintype.card F * (Fintype.card F : ℝ) ^ n := h'
    _ ≤ 2 / Fintype.card F * (Fintype.card F : ℝ) ^ n := by gcongr
    _ = _ := by ring

include hχ hq hψ h2 hn hA hdet hD s in
/-- (D4) `N ≥ qⁿ - 2 q^(n-1)`, written `qⁿ - 2 qⁿ / q`. -/
theorem normN_ge : (Fintype.card F : ℝ) ^ n - 2 * (Fintype.card F : ℝ) ^ n / Fintype.card F ≤
    normN ψ A D := by
  have h1 := one_le_normN ψ A D
  rw [normN_eq_nzCount χ hχ hq ψ hψ h2 hn A hA hdet hD s] at h1 ⊢
  have hp : fpoly A s D ≠ 0 := by
    intro h0
    have : nzCount A s D = 0 := by
      unfold nzCount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x _
      simp [← eval_fpoly, h0]
    rw [this] at h1; norm_num at h1
  have hz := card_zeros_le A s D hp
  have : (nzCount A s D : ℝ) + (univ.filter fun x : Fin n → F => fval A s D x = 0).card =
      (Fintype.card F : ℝ) ^ n := by
    unfold nzCount
    rw [← Nat.cast_add, add_comm, Finset.card_filter_add_card_filter_not (p := fun x : Fin n → F => fval A s D x = 0) (s := univ)]
    simp [card_univ]
  linarith

/-- `N > 0`. -/
theorem normN_pos : 0 < normN ψ A D := lt_of_lt_of_le one_pos (one_le_normN ψ A _)

/-- (D4 (2)) `P(k) ≤ 4 / N`. -/
theorem probK_le (k : Fin n → F) : probK ψ A D k ≤ 4 / normN ψ A D :=
  div_le_div_of_nonneg_right (normSq_Rk_le ψ A D k) (normN_pos ψ A).le

end Fourier

section Special

variable (ψ : AddChar F ℂ) {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (D : F)

/-- `R(k) = 0` when `D Q*(k)` is a nonsquare: probability zero. -/
theorem Rk_nonsquare (k : Fin n → F) (h : ¬ ∃ y : F, y ^ 2 = D * Qstar A k) : Rk ψ A D k = 0 := by
  unfold Rk
  rw [sum_eq_zero]
  intro y hy
  simp only [mem_filter, mem_univ, true_and] at hy
  exact absurd ⟨y, hy⟩ h

/-- `R(k) = 1` when `Q*(k) = 0` (isotropic direction). -/
theorem Rk_isotropic (k : Fin n → F) (h : Qstar A k = 0) : Rk ψ A D k = 1 := by
  unfold Rk
  simp [h, Finset.filter_eq']

/-- `P(0) = 1/N`. -/
theorem probK_zero : probK ψ A D 0 = 1 / normN ψ A D := by
  unfold probK; rw [Rk_zero]; simp

/-- `P(k) = 1/N` for isotropic `k`. -/
theorem probK_isotropic (k : Fin n → F) (h : Qstar A k = 0) : probK ψ A D k = 1 / normN ψ A D := by
  unfold probK; rw [Rk_isotropic ψ A D k h]; simp

/-- `P(k) = 0` when `D Q*(k)` is a nonsquare. -/
theorem probK_nonsquare (k : Fin n → F) (h : ¬ ∃ y : F, y ^ 2 = D * Qstar A k) : probK ψ A D k = 0 := by
  unfold probK; rw [Rk_nonsquare ψ A D k h]; simp

/-- `Q*(λ k₀) = λ² Q*(k₀)`. -/
theorem Qstar_smul (l : F) (k₀ : Fin n → F) : Qstar A (l • k₀) = l ^ 2 * Qstar A k₀ := by
  unfold Qstar
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- The coefficient of the line state at `λ`: `R(λ k₀) ψ(-λ k₀·s)`
(the factor `ψ(-k·s)` of the dual formula `(star)`). -/
def lineCoef (A : Matrix (Fin n) (Fin n) F) (D : F) (s k₀ : Fin n → F) (l : F) : ℂ :=
  Rk ψ A D (l • k₀) * ψ (-((l • k₀) ⬝ᵥ s))

theorem smul_dot_s (l : F) (k₀ s : Fin n → F) : (l • k₀) ⬝ᵥ s = l * (k₀ ⬝ᵥ s) := by
  rw [smul_dotProduct, smul_eq_mul]

/-- Case `D Q*(k₀) = r² ≠ 0`: the coefficient is `ψ(λ (r - k₀·s)) + ψ(λ (-r - k₀·s))`. -/
theorem lineCoef_two (h2 : (2 : F) ≠ 0) (s k₀ : Fin n → F) {r l : F} (hr : r ^ 2 = D * Qstar A k₀)
    (hr0 : r ≠ 0) (hl : l ≠ 0) :
    lineCoef ψ A D s k₀ l = ψ (l * (r - k₀ ⬝ᵥ s)) + ψ (l * (-r - k₀ ⬝ᵥ s)) := by
  have hQ : D * Qstar A (l • k₀) = (l * r) ^ 2 := by
    rw [Qstar_smul, mul_pow, hr]; ring
  have hne : l * r ≠ -(l * r) := by
    intro h
    have : (2 : F) * (l * r) = 0 := by linear_combination h
    exact mul_ne_zero h2 (mul_ne_zero hl hr0) this
  have hset : univ.filter (fun y : F => y ^ 2 = D * Qstar A (l • k₀)) = {l * r, -(l * r)} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hQ]
    constructor
    · intro h
      have : (y - l * r) * (y + l * r) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · rintro (h | h) <;> rw [h]; ring
  unfold lineCoef Rk
  rw [hset, sum_pair hne, smul_dot_s, add_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2 <;> ring

/-- Isotropic case `Q*(k₀) = 0`: the coefficient is the single character `ψ(-λ k₀·s)`. -/
theorem lineCoef_isotropic (s k₀ : Fin n → F) (h : Qstar A k₀ = 0) (l : F) :
    lineCoef ψ A D s k₀ l = ψ (l * (-(k₀ ⬝ᵥ s))) := by
  unfold lineCoef
  rw [Rk_isotropic ψ A D _ (by rw [Qstar_smul, h, mul_zero]), one_mul, smul_dot_s, mul_neg]

/-- Nonsquare case: the line state vanishes. -/
theorem lineCoef_nonsquare (s k₀ : Fin n → F) (h : ¬ ∃ y : F, y ^ 2 = D * Qstar A k₀) {l : F} (hl : l ≠ 0) :
    lineCoef ψ A D s k₀ l = 0 := by
  unfold lineCoef
  rw [Rk_nonsquare ψ A D _ ?_, zero_mul]
  rintro ⟨y, hy⟩
  apply h
  refine ⟨y / l, ?_⟩
  rw [Qstar_smul] at hy
  field_simp
  linear_combination hy

/-- The equation of a peak: `(w + k₀·s)² = D Q*(k₀)` is `w² + 2 w (k₀·s) + k₀ᵀ M k₀ = 0` for
`M = s sᵀ - D A⁻¹`. -/
theorem peak_equation (s k₀ : Fin n → F) (w : F) :
    (w + k₀ ⬝ᵥ s) ^ 2 - D * Qstar A k₀ = w ^ 2 + 2 * w * (k₀ ⬝ᵥ s) + k₀ ⬝ᵥ ((Matrix.vecMulVec s s - D • A⁻¹) *ᵥ k₀) := by
  have h := LegendreRecon.sample_linear w k₀ s (fun i j => D * A⁻¹ i j)
  have e1 : ∑ i, ∑ j, k₀ i * (D * A⁻¹ i j) * k₀ j = D * Qstar A k₀ := by
    unfold Qstar
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e2 : k₀ ⬝ᵥ ((Matrix.vecMulVec s s - D • A⁻¹) *ᵥ k₀) =
      ∑ i, ∑ j, k₀ i * (s i * s j - D * A⁻¹ i j) * k₀ j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.sub_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e2, ← e1]
  have e3 : (w + k₀ ⬝ᵥ s) = (w + ∑ i, k₀ i * s i) := rfl
  rw [e3, h]
  rfl

/-- At a peak `w`, the sampled equation `w² + 2 w (k₀·s) + k₀ᵀ M k₀ = 0` holds. -/
theorem peak_equation_holds (s k₀ : Fin n → F) (w : F) (hw : (w + k₀ ⬝ᵥ s) ^ 2 = D * Qstar A k₀) :
    w ^ 2 + 2 * w * (k₀ ⬝ᵥ s) + k₀ ⬝ᵥ ((Matrix.vecMulVec s s - D • A⁻¹) *ᵥ k₀) = 0 := by
  rw [← peak_equation, hw, sub_self]

end Special

section Line

variable (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)

theorem card_gt_two (h2 : (2 : F) ≠ 0) : 2 < Fintype.card F := by
  rw [Fintype.two_lt_card_iff]
  refine ⟨0, 1, -1, zero_ne_one, ?_, ?_⟩
  · simp
  · intro h
    have : (2 : F) = 0 := by linear_combination h
    exact h2 this

include hψ in
/-- `Σ_{λ ≠ 0} ψ(λ c) = -1` for `c ≠ 0`. -/
theorem sum_erase_psi {c : F} (hc : c ≠ 0) : ∑ l ∈ univ.erase (0 : F), ψ (l * c) = -1 := by
  have hs := AddChar.sum_mulShift (ψ := ψ) c hψ
  simp only [hc, ↓reduceIte] at hs
  rw [← add_sum_erase _ _ (mem_univ (0 : F))] at hs
  simp only [zero_mul, AddChar.map_zero_eq_one] at hs
  linear_combination hs

/-- Fourier transform over `λ ≠ 0` (kernel `ψ(-λ w)`) of the line state `c`. -/
def lineFT (ψ : AddChar F ℂ) (c : F → ℂ) (w : F) : ℂ := ∑ l ∈ univ.erase (0 : F), c l * ψ (-(l * w))

/-- Squared norm of the line state `c`. -/
def lineNorm (c : F → ℂ) : ℝ := ∑ l ∈ univ.erase (0 : F), Complex.normSq (c l)

/-- Probability of measuring `w` after the Fourier transform of the (normalised) line state. -/
def lineProb (ψ : AddChar F ℂ) (c : F → ℂ) (w : F) : ℝ :=
  Complex.normSq (lineFT ψ c w) / (Fintype.card F * lineNorm c)

omit [DecidableEq F] in
theorem sum_erase_eq {α : Type*} [AddCommMonoid α] (f : F → α) [DecidableEq F] (h : f 0 = 0) :
    ∑ l ∈ univ.erase (0 : F), f l = ∑ l, f l := by
  rw [← add_sum_erase _ _ (mem_univ (0 : F)), h, zero_add]

include hψ in
/-- Parseval over `F` for the line Fourier transform. -/
theorem parseval_line (c : F → ℂ) :
    ∑ w, Complex.normSq (lineFT ψ c w) = Fintype.card F * lineNorm c := by
  set g : F → ℂ := fun l => if l = 0 then 0 else c l with hg
  have e1 : ∀ w, lineFT ψ c w = ∑ l, g l * ψ (-(l * w)) := by
    intro w
    unfold lineFT
    rw [← sum_erase_eq (fun l => g l * ψ (-(l * w))) (by simp [hg])]
    exact sum_congr rfl fun l hl => by simp [hg, (mem_erase.mp hl).1]
  have e2 : lineNorm c = ∑ l, Complex.normSq (g l) := by
    unfold lineNorm
    rw [← sum_erase_eq (fun l => Complex.normSq (g l)) (by simp [hg])]
    exact sum_congr rfl fun l hl => by simp [hg, (mem_erase.mp hl).1]
  simp_rw [e1]
  rw [e2]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  have key : ∀ w : F, (Complex.normSq (∑ l, g l * ψ (-(l * w))) : ℂ) =
      ∑ l, ∑ l', g l * (starRingEnd ℂ) (g l') * ψ (w * (l' - l)) := by
    intro w
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl fun l _ => sum_congr rfl fun l' _ => ?_
    simp only [map_mul]
    rw [← AddChar.map_neg_eq_conj]
    have : ψ (w * (l' - l)) = ψ (-(l * w)) * ψ (-(-(l' * w))) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [this]; ring
  rw [sum_congr rfl fun w _ => key w]
  have step : ∀ l l' : F, ∑ w : F, g l * (starRingEnd ℂ) (g l') * ψ (w * (l' - l)) =
      if l = l' then (Fintype.card F : ℂ) * (g l * (starRingEnd ℂ) (g l')) else 0 := by
    intro l l'
    rw [← mul_sum, AddChar.sum_mulShift _ hψ]
    by_cases h : l = l'
    · simp [h]; ring
    · simp [h, sub_eq_zero, Ne.symm h]
  calc ∑ w : F, ∑ l, ∑ l', g l * (starRingEnd ℂ) (g l') * ψ (w * (l' - l))
      = ∑ l, ∑ l', ∑ w : F, g l * (starRingEnd ℂ) (g l') * ψ (w * (l' - l)) := by
        rw [sum_comm]; refine sum_congr rfl fun l _ => ?_; rw [sum_comm]
    _ = ∑ l, (Fintype.card F : ℂ) * (g l * (starRingEnd ℂ) (g l)) := by
        refine sum_congr rfl fun l _ => ?_
        simp_rw [step]
        simp
    _ = _ := by
        rw [← mul_sum]
        congr 1
        refine sum_congr rfl fun l _ => ?_
        rw [Complex.mul_conj]

omit [DecidableEq F] in
theorem lineFT_congr [DecidableEq F] (ψ : AddChar F ℂ) {c c' : F → ℂ} (h : ∀ l, l ≠ 0 → c l = c' l) (w : F) :
    lineFT ψ c w = lineFT ψ c' w :=
  sum_congr rfl fun l hl => by rw [h l (mem_erase.mp hl).1]

omit [DecidableEq F] in
theorem lineNorm_congr [DecidableEq F] {c c' : F → ℂ} (h : ∀ l, l ≠ 0 → c l = c' l) :
    lineNorm c = lineNorm c' :=
  sum_congr rfl fun l hl => by rw [h l (mem_erase.mp hl).1]

omit [DecidableEq F] in
theorem lineProb_congr [DecidableEq F] (ψ : AddChar F ℂ) {c c' : F → ℂ} (h : ∀ l, l ≠ 0 → c l = c' l) (w : F) :
    lineProb ψ c w = lineProb ψ c' w := by
  unfold lineProb; rw [lineFT_congr ψ h, lineNorm_congr h]

theorem normSq_psi_add (x y : F) :
    (Complex.normSq (ψ x + ψ y) : ℂ) = 2 + ψ (x - y) + ψ (y - x) := by
  rw [← Complex.mul_conj, map_add, ← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj]
  have h1 : ψ x * ψ (-x) = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : ψ y * ψ (-y) = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h3 : ψ x * ψ (-y) = ψ (x - y) := by rw [← AddChar.map_add_eq_mul, sub_eq_add_neg]
  have h4 : ψ y * ψ (-x) = ψ (y - x) := by rw [← AddChar.map_add_eq_mul, sub_eq_add_neg]
  linear_combination h1 + h2 + h3 + h4

include hψ in
/-- Norm squared of the two-root line state is `2 (q - 2)` when the roots differ (NOTES D4 (4)). -/
theorem lineNorm_two {a b : F} (hab : a ≠ b) :
    lineNorm (fun l => ψ (l * a) + ψ (l * b)) = 2 * ((Fintype.card F : ℝ) - 2) := by
  apply Complex.ofReal_injective
  unfold lineNorm
  rw [Complex.ofReal_sum]
  have : ∀ l ∈ univ.erase (0 : F), ((Complex.normSq (ψ (l * a) + ψ (l * b)) : ℝ) : ℂ) =
      2 + ψ (l * (a - b)) + ψ (l * (b - a)) := by
    intro l _
    rw [normSq_psi_add]; congr 3 <;> ring
  rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, sum_const,
    sum_erase_psi ψ hψ (sub_ne_zero.mpr hab), sum_erase_psi ψ hψ (sub_ne_zero.mpr hab.symm),
    card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos]
  push_cast
  ring

include hψ in
/-- The peak at `u`: the transform of `ψ(λ u) + ψ(λ v)` at `u` is `q - 2` (reuses `line_peak`). -/
theorem lineFT_peak {u v : F} (huv : u ≠ v) :
    lineFT ψ (fun l => ψ (l * u) + ψ (l * v)) u = (Fintype.card F : ℂ) - 2 :=
  LegendreRecon.line_peak ψ hψ huv

include hψ in
/-- Peak probability `(q - 2) / (2 q)` for each of the two roots (NOTES D4 (4)). -/
theorem lineProb_peak (h2 : (2 : F) ≠ 0) {u v : F} (huv : u ≠ v) :
    lineProb ψ (fun l => ψ (l * u) + ψ (l * v)) u = ((Fintype.card F : ℝ) - 2) / (2 * Fintype.card F) := by
  have hq : (2 : ℝ) < Fintype.card F := by exact_mod_cast card_gt_two h2
  unfold lineProb
  rw [lineFT_peak ψ hψ huv, lineNorm_two ψ hψ huv]
  have : Complex.normSq ((Fintype.card F : ℂ) - 2) = ((Fintype.card F : ℝ) - 2) ^ 2 := by
    have : ((Fintype.card F : ℂ) - 2) = (((Fintype.card F : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.normSq_ofReal]; ring
  rw [this]
  field_simp

include hψ in
/-- Peak amplitude `(q - 2) / sqrt (2 q (q - 2))`. -/
theorem lineAmp_peak (h2 : (2 : F) ≠ 0) {u v : F} (huv : u ≠ v) :
    ‖lineFT ψ (fun l => ψ (l * u) + ψ (l * v)) u‖ /
        Real.sqrt (Fintype.card F * lineNorm (fun l => ψ (l * u) + ψ (l * v))) =
      ((Fintype.card F : ℝ) - 2) / Real.sqrt (2 * Fintype.card F * ((Fintype.card F : ℝ) - 2)) := by
  have hq : (2 : ℝ) < Fintype.card F := by exact_mod_cast card_gt_two h2
  rw [lineFT_peak ψ hψ huv, lineNorm_two ψ hψ huv]
  have : ‖(Fintype.card F : ℂ) - 2‖ = (Fintype.card F : ℝ) - 2 := by
    have : ((Fintype.card F : ℂ) - 2) = (((Fintype.card F : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [this]
  congr 2
  ring

include hψ in
/-- The probabilities over `w` sum to one. -/
theorem lineProb_sum (c : F → ℂ) (hc : lineNorm c ≠ 0) : ∑ w, lineProb ψ c w = 1 := by
  unfold lineProb
  rw [← sum_div, parseval_line ψ hψ c]
  exact div_self (mul_ne_zero card_pos_real.ne' hc)

include hψ in
/-- The other `w` carry total probability `2/q`. -/
theorem lineProb_others (h2 : (2 : F) ≠ 0) {u v : F} (huv : u ≠ v) :
    ∑ w ∈ (univ.erase u).erase v, lineProb ψ (fun l => ψ (l * u) + ψ (l * v)) w = 2 / Fintype.card F := by
  have hq : (2 : ℝ) < Fintype.card F := by exact_mod_cast card_gt_two h2
  have hn : lineNorm (fun l => ψ (l * u) + ψ (l * v)) ≠ 0 := by
    rw [lineNorm_two ψ hψ huv]; nlinarith
  have h1 := lineProb_sum ψ hψ _ hn
  rw [← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _ (mem_erase.mpr ⟨huv.symm, mem_univ v⟩),
    lineProb_peak ψ hψ h2 huv] at h1
  have hvu : lineProb ψ (fun l => ψ (l * u) + ψ (l * v)) v = ((Fintype.card F : ℝ) - 2) / (2 * Fintype.card F) := by
    have := lineProb_peak ψ hψ h2 huv.symm
    rw [← this]; unfold lineProb lineFT lineNorm
    simp_rw [add_comm (ψ _) (ψ _)]
  rw [hvu] at h1
  have hc := card_pos_real (F := F)
  field_simp at h1
  rw [eq_div_iff hc.ne']
  linarith

include hψ in
/-- Isotropic line state `ψ(λ u)`: norm squared `q - 1`. -/
theorem lineNorm_iso (u : F) : lineNorm (fun l => ψ (l * u)) = (Fintype.card F : ℝ) - 1 := by
  unfold lineNorm
  simp only [normSq_psi, sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub Fintype.card_pos]; push_cast; ring

include hψ in
/-- Isotropic line state: the transform at `u` is `q - 1`. -/
theorem lineFT_iso (u : F) : lineFT ψ (fun l => ψ (l * u)) u = (Fintype.card F : ℂ) - 1 := by
  unfold lineFT
  have : ∀ l ∈ univ.erase (0 : F), ψ (l * u) * ψ (-(l * u)) = 1 := fun l _ => by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [sum_congr rfl this]
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub Fintype.card_pos]; push_cast; ring

include hψ in
/-- Isotropic line state: probability `(q - 1) / q` at the single peak. -/
theorem lineProb_iso (h2 : (2 : F) ≠ 0) (u : F) :
    lineProb ψ (fun l => ψ (l * u)) u = ((Fintype.card F : ℝ) - 1) / Fintype.card F := by
  have hq : (2 : ℝ) < Fintype.card F := by exact_mod_cast card_gt_two h2
  unfold lineProb
  rw [lineFT_iso ψ hψ, lineNorm_iso ψ hψ]
  have : Complex.normSq ((Fintype.card F : ℂ) - 1) = ((Fintype.card F : ℝ) - 1) ^ 2 := by
    have : ((Fintype.card F : ℂ) - 1) = (((Fintype.card F : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.normSq_ofReal]; ring
  rw [this]
  have : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  field_simp

include hψ in
/-- Isotropic line state: peak amplitude `(q - 1) / sqrt (q (q - 1))`. -/
theorem lineAmp_iso (h2 : (2 : F) ≠ 0) (u : F) :
    ‖lineFT ψ (fun l => ψ (l * u)) u‖ / Real.sqrt (Fintype.card F * lineNorm (fun l => ψ (l * u))) =
      ((Fintype.card F : ℝ) - 1) / Real.sqrt (Fintype.card F * ((Fintype.card F : ℝ) - 1)) := by
  have hq : (2 : ℝ) < Fintype.card F := by exact_mod_cast card_gt_two h2
  rw [lineFT_iso ψ hψ, lineNorm_iso ψ hψ]
  have : ‖(Fintype.card F : ℂ) - 1‖ = (Fintype.card F : ℝ) - 1 := by
    have : ((Fintype.card F : ℂ) - 1) = (((Fintype.card F : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [this]

/-! ### The line states of one run, in terms of `A, D, s, k₀` -/

include hψ in
/-- (D4 (3)-(4)), two roots `D Q*(k₀) = r² ≠ 0`: the line state has norm squared `2 (q - 2)`, each of the
two outcomes `w = ±r - k₀·s` has probability `(q - 2) / (2 q)`, the other outcomes together `2 / q`, and
both peaks satisfy `(w + k₀·s)² = D Q*(k₀)`. -/
theorem line_two_roots (h2 : (2 : F) ≠ 0) (s k₀ : Fin n → F) {r : F} (hr : r ^ 2 = D * Qstar A k₀)
    (hr0 : r ≠ 0) :
    (r - k₀ ⬝ᵥ s ≠ -r - k₀ ⬝ᵥ s) ∧
    lineNorm (lineCoef ψ A D s k₀) = 2 * ((Fintype.card F : ℝ) - 2) ∧
    lineProb ψ (lineCoef ψ A D s k₀) (r - k₀ ⬝ᵥ s) = ((Fintype.card F : ℝ) - 2) / (2 * Fintype.card F) ∧
    lineProb ψ (lineCoef ψ A D s k₀) (-r - k₀ ⬝ᵥ s) = ((Fintype.card F : ℝ) - 2) / (2 * Fintype.card F) ∧
    ∑ w ∈ (univ.erase (r - k₀ ⬝ᵥ s)).erase (-r - k₀ ⬝ᵥ s), lineProb ψ (lineCoef ψ A D s k₀) w =
      2 / Fintype.card F ∧
    ((r - k₀ ⬝ᵥ s) + k₀ ⬝ᵥ s) ^ 2 = D * Qstar A k₀ ∧
    ((-r - k₀ ⬝ᵥ s) + k₀ ⬝ᵥ s) ^ 2 = D * Qstar A k₀ := by
  have hne : r - k₀ ⬝ᵥ s ≠ -r - k₀ ⬝ᵥ s := by
    intro h
    have : (2 : F) * r = 0 := by linear_combination h
    exact mul_ne_zero h2 hr0 this
  have hcong : ∀ l, l ≠ 0 → lineCoef ψ A D s k₀ l =
      ψ (l * (r - k₀ ⬝ᵥ s)) + ψ (l * (-r - k₀ ⬝ᵥ s)) := fun l hl => lineCoef_two ψ A D h2 s k₀ hr hr0 hl
  refine ⟨hne, ?_, ?_, ?_, ?_, by rw [← hr]; ring_nf, by rw [← hr]; ring_nf⟩
  · rw [lineNorm_congr hcong]; exact lineNorm_two ψ hψ hne
  · rw [lineProb_congr ψ hcong]; exact lineProb_peak ψ hψ h2 hne
  · rw [lineProb_congr ψ (fun l hl => (hcong l hl).trans (add_comm _ _))]
    exact lineProb_peak ψ hψ h2 hne.symm
  · have := lineProb_others ψ hψ h2 hne
    rw [← this]
    exact sum_congr rfl fun w _ => lineProb_congr ψ hcong w

include hψ in
/-- Peak amplitude of the two-root line state at `w = r - k₀·s`: `(q - 2) / sqrt (2 q (q - 2))`. -/
theorem line_two_roots_amp (h2 : (2 : F) ≠ 0) (s k₀ : Fin n → F) {r : F} (hr : r ^ 2 = D * Qstar A k₀)
    (hr0 : r ≠ 0) :
    ‖lineFT ψ (lineCoef ψ A D s k₀) (r - k₀ ⬝ᵥ s)‖ /
        Real.sqrt (Fintype.card F * lineNorm (lineCoef ψ A D s k₀)) =
      ((Fintype.card F : ℝ) - 2) / Real.sqrt (2 * Fintype.card F * ((Fintype.card F : ℝ) - 2)) := by
  have hne : r - k₀ ⬝ᵥ s ≠ -r - k₀ ⬝ᵥ s := by
    intro h
    have : (2 : F) * r = 0 := by linear_combination h
    exact mul_ne_zero h2 hr0 this
  have hcong : ∀ l, l ≠ 0 → lineCoef ψ A D s k₀ l =
      ψ (l * (r - k₀ ⬝ᵥ s)) + ψ (l * (-r - k₀ ⬝ᵥ s)) := fun l hl => lineCoef_two ψ A D h2 s k₀ hr hr0 hl
  rw [lineFT_congr ψ hcong, lineNorm_congr hcong]
  exact lineAmp_peak ψ hψ h2 hne

include hψ in
/-- (D4 (3)-(4)), isotropic direction `Q*(k₀) = 0`: norm squared `q - 1`, single peak at `w = -k₀·s`
with probability `(q - 1) / q` and amplitude `(q - 1) / sqrt (q (q - 1))`; the peak satisfies
`(w + k₀·s)² = D Q*(k₀)`. -/
theorem line_isotropic (h2 : (2 : F) ≠ 0) (s k₀ : Fin n → F) (h : Qstar A k₀ = 0) :
    lineNorm (lineCoef ψ A D s k₀) = (Fintype.card F : ℝ) - 1 ∧
    lineProb ψ (lineCoef ψ A D s k₀) (-(k₀ ⬝ᵥ s)) = ((Fintype.card F : ℝ) - 1) / Fintype.card F ∧
    ‖lineFT ψ (lineCoef ψ A D s k₀) (-(k₀ ⬝ᵥ s))‖ /
        Real.sqrt (Fintype.card F * lineNorm (lineCoef ψ A D s k₀)) =
      ((Fintype.card F : ℝ) - 1) / Real.sqrt (Fintype.card F * ((Fintype.card F : ℝ) - 1)) ∧
    (-(k₀ ⬝ᵥ s) + k₀ ⬝ᵥ s) ^ 2 = D * Qstar A k₀ := by
  have hcong : ∀ l, l ≠ 0 → lineCoef ψ A D s k₀ l = ψ (l * (-(k₀ ⬝ᵥ s))) :=
    fun l _ => lineCoef_isotropic ψ A D s k₀ h l
  refine ⟨?_, ?_, ?_, by rw [h]; ring⟩
  · rw [lineNorm_congr hcong]; exact lineNorm_iso ψ hψ _
  · rw [lineProb_congr ψ hcong]; exact lineProb_iso ψ hψ h2 _
  · rw [lineFT_congr ψ hcong, lineNorm_congr hcong]; exact lineAmp_iso ψ hψ h2 _

include hψ in
/-- Non-vacuity: the two-root peak needs distinct roots. For `u = v` the transform at `u` is `2 (q - 1)`,
not `q - 2`. -/
theorem lineFT_peak_fails_equal (u : F) :
    lineFT ψ (fun l => ψ (l * u) + ψ (l * u)) u = 2 * ((Fintype.card F : ℂ) - 1) ∧
      2 * ((Fintype.card F : ℂ) - 1) ≠ (Fintype.card F : ℂ) - 2 := by
  refine ⟨?_, ?_⟩
  · have h := lineFT_iso ψ hψ u
    unfold lineFT at h ⊢
    rw [← h, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  · intro h
    have h0 : (Fintype.card F : ℂ) = 0 := by linear_combination h
    exact Fintype.card_pos.ne' (by exact_mod_cast h0)

end Line

section Main

variable (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
  (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : Even n) (A : Matrix (Fin n) (Fin n) F) (hA : A.IsSymm)
  (hdet : IsUnit A.det) {D : F} (hD : D ≠ 0) (s : Fin n → F)

include hχ hq hψ h2 hn hA hdet hD in
/-- (D4 (2)) `P(k) = |R(k)|²/N = |F(k)|² / (qⁿ N)` with `N = #{x : f(x) ≠ 0}`. -/
theorem probK_eq_fourier (k : Fin n → F) :
    probK ψ A D k = Complex.normSq (Fcoef χ ψ A s D k) / ((Fintype.card F : ℝ) ^ n * nzCount A s D) := by
  have hc : (0 : ℝ) < Fintype.card F := card_pos_real
  unfold probK
  rw [normN_eq_nzCount χ hχ hq ψ hψ h2 hn A hA hdet hD s, normSq_fourier χ hχ hq ψ hψ h2 hn A hA hdet hD s k]
  have : (0 : ℝ) < nzCount A s D := by
    rw [← normN_eq_nzCount χ hχ hq ψ hψ h2 hn A hA hdet hD s]; exact normN_pos ψ A
  field_simp

include hχ hq hψ h2 hn hA hdet hD s in
/-- (D4 (2)) `P(k) ≤ 4 / N ≤ 4 / (qⁿ - 2 qⁿ/q)`. -/
theorem probK_le_explicit (k : Fin n → F) :
    probK ψ A D k ≤ 4 / ((Fintype.card F : ℝ) ^ n - 2 * (Fintype.card F : ℝ) ^ n / Fintype.card F) := by
  have hq3 : (2 : ℝ) < Fintype.card F := by exact_mod_cast card_gt_two h2
  have hc : (0 : ℝ) < Fintype.card F := card_pos_real
  have hpos : 0 < (Fintype.card F : ℝ) ^ n - 2 * (Fintype.card F : ℝ) ^ n / Fintype.card F := by
    have : 2 * (Fintype.card F : ℝ) ^ n / Fintype.card F = (2 / Fintype.card F) * (Fintype.card F : ℝ) ^ n := by
      ring
    rw [this]
    have h3 : (2 / Fintype.card F : ℝ) < 1 := by rw [div_lt_one hc]; exact hq3
    nlinarith [pow_pos hc n]
  calc probK ψ A D k ≤ 4 / normN ψ A D := probK_le ψ A k
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hpos (normN_ge χ hχ hq ψ hψ h2 hn A hA hdet hD s)

end Main

section Content

/-- Non-vacuity of the hypotheses of the main theorems: `F = ZMod 5`, `n = 2`, `A = 1`, `D = 1`,
`s = 0`, the quadratic character and the standard additive character. -/
theorem content_hypotheses :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    ∃ (χ : MulChar (ZMod 5) ℂ) (ψ : AddChar (ZMod 5) ℂ), χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧
      (2 : ZMod 5) ≠ 0 ∧ Even 2 ∧ (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)).IsSymm ∧
      IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)).det ∧ (1 : ZMod 5) ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hr : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨h1, h2, -⟩ := LegendreRecon.gauss_hypotheses (F := ZMod 5) hr
  exact ⟨_, ZMod.stdAddChar, h1, h2, ZMod.isPrimitive_stdAddChar 5, by decide, ⟨1, rfl⟩,
    Matrix.isSymm_one, by simp, one_ne_zero⟩

/-- The conclusion `N ≥ qⁿ - 2 qⁿ/q` is a real constraint: without `D ≠ 0` and nondegeneracy the
quantity `N` can be `0` (take `n = 0`, `A` empty and `D = 0`, so `f ≡ 0`): then `N = 0 < 1 = qⁿ - 2qⁿ/q`
is false for `q ≥ 3`. Here for `F = ZMod 5`: the count of nonzeros of the zero polynomial is `0`. -/
theorem content_N_can_fail : have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    nzCount (n := 0) (F := ZMod 5) (1 : Matrix (Fin 0) (Fin 0) (ZMod 5)) (fun _ => 0) 0 = 0 ∧
      (0 : ℝ) < (5 : ℝ) ^ 0 - 2 * (5 : ℝ) ^ 0 / 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨?_, by norm_num⟩
  unfold nzCount fval
  simp

end Content

end LegB

end

#print axioms LegB.normSq_fourier
#print axioms LegB.normN_eq_nzCount
#print axioms LegB.normN_ge
#print axioms LegB.probK_le
#print axioms LegB.probK_eq_fourier
#print axioms LegB.probK_le_explicit
#print axioms LegB.line_two_roots
#print axioms LegB.line_two_roots_amp
#print axioms LegB.line_isotropic
#print axioms LegB.peak_equation_holds
#print axioms LegB.content_hypotheses
