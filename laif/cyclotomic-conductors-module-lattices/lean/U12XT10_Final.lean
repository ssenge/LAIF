import Mathlib
import CycC
import U12XT10_Num
import U12XT10_Main
import U12XT10_Ring

/-!
# Theorem 10 (b): invertibility of the square block and the normal form

* the normal form of an instance with an invertible square block (algebra over a commutative ring);
* the lower bound for the probability that a uniform square matrix over `R_q` is invertible, from the product
  formula over the prime ideals above `q`.
-/

namespace U12XT10

open Finset Matrix

/-! ### Normal form -/
section NormalForm

variable {R : Type*} [CommRing R] {d : ℕ} {ι : Type*} [Fintype ι]

/-- The secret is recovered from the error of the square block. -/
theorem nf_secret (A1 : Matrix (Fin d) (Fin d) R) (hA : IsUnit A1.det) (s e1 : Fin d → R) :
    s = A1⁻¹ *ᵥ ((A1 *ᵥ s + e1) - e1) := by
  rw [add_sub_cancel_right, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]

/-- The transformed instance: `u2 - A2 A1⁻¹ u1 = B e1 + e2` with `B = -(A2 A1⁻¹)`. -/
theorem nf_instance (A1 : Matrix (Fin d) (Fin d) R) (hA : IsUnit A1.det) (A2 : Matrix ι (Fin d) R)
    (s e1 : Fin d → R) (e2 : ι → R) :
    (A2 *ᵥ s + e2) - A2 *ᵥ (A1⁻¹ *ᵥ (A1 *ᵥ s + e1)) =
      (-(A2 * (A1⁻¹ : Matrix (Fin d) (Fin d) R))) *ᵥ e1 + e2 := by
  have hs : A1⁻¹ *ᵥ (A1 *ᵥ s) = s := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  simp only [Matrix.mulVec_add, hs, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  abel

/-- `A2 ↦ -(A2 A1⁻¹)` is a bijection, so the transformed matrix is uniform when `A2` is. -/
noncomputable def nfEquiv (A1 : Matrix (Fin d) (Fin d) R) (hA : IsUnit A1.det) :
    Matrix ι (Fin d) R ≃ Matrix ι (Fin d) R where
  toFun X := -(X * A1⁻¹)
  invFun Y := -(Y * A1)
  left_inv X := by
    simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA]
  right_inv Y := by
    simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA]

end NormalForm

/-! ### Real estimates -/
section Estimates

lemma exp_neg_two_le (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : Real.exp (-2 * y) ≤ 1 - y := by
  have h : 1 + 2 * y ≤ Real.exp (2 * y) := by linarith [Real.add_one_le_exp (2 * y)]
  have he : Real.exp (-2 * y) = (Real.exp (2 * y))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [he, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  calc (1 - y)⁻¹ ≤ 1 + 2 * y := by
        rw [inv_le_iff_one_le_mul₀' (by linarith)]; nlinarith
    _ ≤ _ := h

lemma geom_partial_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (d : ℕ) :
    ∑ l ∈ range d, x ^ (l + 1) ≤ x / (1 - x) := by
  have key : ∀ d : ℕ, ∑ l ∈ range d, x ^ (l + 1) = x / (1 - x) - x ^ (d + 1) / (1 - x) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_range_succ, ih]
      have : (1 - x) ≠ 0 := by linarith
      field_simp; ring
  rw [key]; have : 0 ≤ x ^ (d + 1) / (1 - x) := div_nonneg (by positivity) (by linarith)
  linarith

/-- Case I factor: `∏_{l<d} (1 - x^{l+1}) ≥ exp(-4x)` for `0 ≤ x ≤ 1/2`. -/
theorem caseI_factor (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (d : ℕ) :
    Real.exp (-4 * x) ≤ ∏ l ∈ range d, (1 - x ^ (l + 1)) := by
  have hx1 : x < 1 := by linarith
  have hterm : ∀ l ∈ range d, Real.exp (-2 * x ^ (l + 1)) ≤ 1 - x ^ (l + 1) := by
    intro l _
    apply exp_neg_two_le _ (by positivity)
    calc x ^ (l + 1) ≤ x ^ 1 := pow_le_pow_of_le_one h0 hx1.le (by omega)
      _ ≤ 1 / 2 := by simpa using h1
  have hprod : ∏ l ∈ range d, Real.exp (-2 * x ^ (l + 1)) ≤ ∏ l ∈ range d, (1 - x ^ (l + 1)) :=
    by gcongr with l hl; exact hterm l hl
  rw [← Real.exp_sum] at hprod
  refine le_trans (Real.exp_le_exp.2 ?_) hprod
  have hs := geom_partial_le x h0 hx1 d
  have : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [← mul_sum]; nlinarith

/-- Case I prime: `g` primes of norm `p^f`; the factor is at least `e^{-4}` when `g x ≤ 1`, `x = p^{-f} ≤ 1/2`. -/
theorem caseI_contrib (x : ℝ) (g d : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (hg : (g:ℝ) * x ≤ 1) :
    Real.exp (-4) ≤ (∏ l ∈ range d, (1 - x ^ (l + 1))) ^ g := by
  have h := caseI_factor x h0 h1 d
  have hp : (Real.exp (-4 * x)) ^ g ≤ (∏ l ∈ range d, (1 - x ^ (l + 1))) ^ g :=
    pow_le_pow_left₀ (Real.exp_pos _).le h g
  rw [← Real.exp_nat_mul] at hp
  refine le_trans (Real.exp_le_exp.2 ?_) hp
  nlinarith

/-- Product of `1 - a_l`: `1 - ∑ a_l ≤ ∏ (1 - a_l)` for `a_l ∈ [0,1]`. -/
theorem one_sub_sum_le_prod (a : ℕ → ℝ) (h0 : ∀ l, 0 ≤ a l) (h1 : ∀ l, a l ≤ 1) (d : ℕ) :
    1 - ∑ l ∈ range d, a l ≤ ∏ l ∈ range d, (1 - a l) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, prod_range_succ]
    have hp : 0 ≤ ∏ l ∈ range d, (1 - a l) := prod_nonneg (fun l _ => by linarith [h1 l])
    have hsn : 0 ≤ ∑ l ∈ range d, a l := sum_nonneg (fun l _ => h0 l)
    have h1a : 0 ≤ 1 - a d := by linarith [h1 d]
    by_cases hs : 0 ≤ 1 - ∑ l ∈ range d, a l
    · nlinarith [h0 d, mul_le_mul_of_nonneg_right ih h1a, mul_nonneg hsn (h0 d)]
    · nlinarith [h0 d, mul_nonneg hp h1a]

/-- Case II factor: for `Q ≥ 2` and `N` primes of norm `Q`, `(∏_{l<d} (1 - Q^{-(l+1)}))^N ≥ 1 - N/(Q - 1)`. -/
theorem caseII_factor (Q : ℝ) (hQ : 2 ≤ Q) (N d : ℕ) :
    1 - (N:ℝ) / (Q - 1) ≤ (∏ l ∈ range d, (1 - (Q⁻¹) ^ (l + 1))) ^ N := by
  have hQ0 : 0 < Q := by linarith
  have hx0 : 0 ≤ Q⁻¹ := by positivity
  have hx1 : Q⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hQ0 (by norm_num)]; simpa using hQ
  have hx : Q⁻¹ < 1 := by linarith
  have h1 : 1 - 1 / (Q - 1) ≤ ∏ l ∈ range d, (1 - (Q⁻¹) ^ (l + 1)) := by
    have := one_sub_sum_le_prod (fun l => (Q⁻¹) ^ (l + 1)) (fun l => by positivity)
      (fun l => by
        calc (Q⁻¹) ^ (l + 1) ≤ (Q⁻¹) ^ 1 := pow_le_pow_of_le_one hx0 hx.le (by omega)
          _ ≤ 1 := by simpa using hx.le) d
    refine le_trans ?_ this
    have hs := geom_partial_le Q⁻¹ hx0 hx d
    have : Q⁻¹ / (1 - Q⁻¹) = 1 / (Q - 1) := by
      have : (Q - 1) ≠ 0 := by linarith
      field_simp
    linarith
  have hb := one_add_mul_le_pow (a := -(1 / (Q - 1))) (by
    have : 1 / (Q - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith) N
  refine le_trans ?_ (pow_le_pow_left₀ (by
    have : 1 / (Q - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith) h1 N)
  have e : (N:ℝ) / (Q - 1) = N * (1 / (Q - 1)) := by ring
  rw [e]
  have e2 : (1 + -(1 / (Q - 1))) = 1 - 1 / (Q - 1) := by ring
  rw [e2] at hb
  linarith

end Estimates


/-! ### Lemma 13 (b): probability that the square block is invertible -/
section Invertible

/-- The invertibility probability `∏_P ∏_{l ≤ d} (1 - Nm(P)^{-l})` is at least `e^{-4w} / (2 (ln 2q)^{1/2})`.
Case I data: `w` rational primes dividing the conductor, each with `g_j` prime ideals of norm `1/x_j`, `x_j ≤ 1/2`,
`g_j x_j ≤ 1`. Case II data: `ℓ ≤ ln (2q)` rational primes `p_i` not dividing the conductor, `N_i` prime ideals of norm
`Q_i`, with `Q_i - 1 ≥ 2 N_i i`. -/
theorem thm10b_inv_bound (w ℓ d : ℕ) (q : ℝ) (hq : 2 ≤ q) (hℓ : (ℓ:ℝ) ≤ Real.log (2 * q))
    (x : Fin w → ℝ) (g : Fin w → ℕ) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1 / 2)
    (hg : ∀ j, (g j : ℝ) * x j ≤ 1)
    (Q : ℕ → ℝ) (N : ℕ → ℕ) (hQ : ∀ i ∈ Icc 1 ℓ, 2 ≤ Q i)
    (hN : ∀ i ∈ Icc 1 ℓ, 2 * (N i : ℝ) * i ≤ Q i - 1) :
    Real.exp (-4 * w) / (2 * Real.sqrt (Real.log (2 * q))) ≤
      (∏ j : Fin w, (∏ l ∈ range d, (1 - x j ^ (l + 1))) ^ g j) *
      ∏ i ∈ Icc 1 ℓ, (∏ l ∈ range d, (1 - ((Q i)⁻¹) ^ (l + 1))) ^ N i := by
  have hlog : 1 < Real.log (2 * q) := by
    have h4 : Real.log 4 ≤ Real.log (2 * q) := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hA : Real.exp (-4 * w) ≤ ∏ j : Fin w, (∏ l ∈ range d, (1 - x j ^ (l + 1))) ^ g j := by
    have : ∀ j ∈ (univ : Finset (Fin w)), Real.exp (-4) ≤ (∏ l ∈ range d, (1 - x j ^ (l + 1))) ^ g j :=
      fun j _ => caseI_contrib (x j) (g j) d (hx0 j) (hx1 j) (hg j)
    have h2 : ∏ j : Fin w, Real.exp (-4) ≤ ∏ j : Fin w, (∏ l ∈ range d, (1 - x j ^ (l + 1))) ^ g j :=
      Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) this
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    rw [← Real.exp_nat_mul] at h2
    calc Real.exp (-4 * w) = Real.exp (w * -4) := by ring_nf
      _ ≤ _ := h2
  have hZ : ∏ i ∈ Icc 1 ℓ, (1 - 1 / (2 * (i:ℝ))) ≤
      ∏ i ∈ Icc 1 ℓ, (∏ l ∈ range d, (1 - ((Q i)⁻¹) ^ (l + 1))) ^ N i := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro i hi
      have hi1 : (1:ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.1 hi).1
      have : 1 / (2 * (i:ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · intro i hi
      have hi1 : (1:ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.1 hi).1
      refine le_trans ?_ (caseII_factor (Q i) (hQ i hi) (N i) d)
      have hQ1 : 0 < Q i - 1 := by linarith [hQ i hi]
      have : (N i : ℝ) / (Q i - 1) ≤ 1 / (2 * i) := by
        rw [div_le_div_iff₀ hQ1 (by linarith)]; nlinarith [hN i hi]
      linarith
  have hW := CycC.wallis_lower ℓ
  have hL : 0 < Real.sqrt (Real.log (2 * q)) := Real.sqrt_pos.2 (by linarith)
  have hB : 1 / (2 * Real.sqrt (Real.log (2 * q))) ≤
      ∏ i ∈ Icc 1 ℓ, (∏ l ∈ range d, (1 - ((Q i)⁻¹) ^ (l + 1))) ^ N i := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · subst h0
      rw [show Finset.Icc 1 0 = (∅ : Finset ℕ) from by decide, Finset.prod_empty]
      have : 1 ≤ Real.sqrt (Real.log (2 * q)) := by
        simpa using Real.sqrt_le_sqrt hlog.le
      rw [div_le_one (by linarith)]; linarith
    · refine le_trans ?_ (hW.trans hZ)
      have hsq : Real.sqrt ℓ ≤ Real.sqrt (Real.log (2 * q)) := Real.sqrt_le_sqrt hℓ
      have hℓ0 : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 (by exact_mod_cast h0)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hcomb := _root_.mul_le_mul hA hB (by positivity) (Finset.prod_nonneg (fun j _ => by
    exact pow_nonneg (by
      have := caseI_factor (x j) (hx0 j) (hx1 j) d
      exact le_trans (Real.exp_pos _).le this) _))
  calc Real.exp (-4 * w) / (2 * Real.sqrt (Real.log (2 * q)))
      = Real.exp (-4 * w) * (1 / (2 * Real.sqrt (Real.log (2 * q)))) := by ring
    _ ≤ _ := hcomb

/-- The second bound of (b): a single prime `q` not dividing the conductor, `N` prime ideals of norm `Q`
with `Q - 1 ≥ 2 N`: the probability is at least `1/2`. -/
theorem thm10b_inv_half (Q : ℝ) (N d : ℕ) (hQ : 2 ≤ Q) (hN : 2 * (N:ℝ) ≤ Q - 1) :
    1 / 2 ≤ (∏ l ∈ range d, (1 - (Q⁻¹) ^ (l + 1))) ^ N := by
  refine le_trans ?_ (caseII_factor Q hQ N d)
  have hQ1 : 0 < Q - 1 := by linarith
  have : (N:ℝ) / (Q - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hQ1 (by norm_num)]; nlinarith
  linarith

end Invertible

end U12XT10
