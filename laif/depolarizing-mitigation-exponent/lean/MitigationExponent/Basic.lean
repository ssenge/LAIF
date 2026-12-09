import Mathlib

/-!
# Coefficient and counting steps of the optimal exponent of one-copy mitigation of local depolarizing noise

The single-qubit channel D(ρ) = qρ + (1 − q) I/2 with q = 1 − ε has inverse D⁻¹ = c_I · id + c_X Σ_P P(·)P with
c_I = (1 + 3/q)/4 and c_X = (1 − 1/q)/4. This file proves:

* `coeff_action`, `string_action`: in the Pauli basis, Σ_E c_E χ(E, σ) is 1 on the identity and 1/q on X, Y, Z, and on
  n-qubit strings it is (1/q)^{w(σ)}, where w is the weight and χ the commutation sign.
* `abs_coeff_sum`, `string_abs_sum`: Σ|c| = γ = (1 + ε/2)/(1 − ε) per qubit and γⁿ on n qubits (the coefficient sum of
  probabilistic error cancellation), and `perr_eq`: 3|c_X|/γ = p = 3ε/(2(2 + ε)).
* `hs_factor_le`, `ghz_factor`: every factor (1/q)^{w} is at most (1/q)ⁿ, with equality at weight n.
* `class_bound`, `syndrome_bound`: for signed weights a_h with |a_h| = P(h), each class satisfies
  |Σ_{h ∈ s} a_h| ≥ 2P(r_s) − P(s), and summed over classes Σ_s |Σ_{h ∈ s} a_h| ≥ 2 Σ_s P(r_s) − Σ_h P(h).
* `card_heavy_le`, `union_bound`: at most 1/t outcomes have probability at least t, and the union bound of the
  random-coding step.
* `collision_le`, `avg_member_le`: 2^m/(4^m − 1) ≤ (4/3)/2^m for m ≥ 1, and the average membership bound.

The operator-level steps (unbiasedness, trace norms, stabilizer states) are not part of this file.
-/

namespace MitigationExponent

open Finset

/-- PEC coefficient of the identity. -/
noncomputable def cI (q : ℝ) : ℝ := (1 + 3 / q) / 4
/-- PEC coefficient of each of X, Y, Z. -/
noncomputable def cX (q : ℝ) : ℝ := (1 - 1 / q) / 4
/-- The PEC overhead per qubit. -/
noncomputable def gam (ε : ℝ) : ℝ := (1 + ε / 2) / (1 - ε)
/-- The induced Pauli error rate. -/
noncomputable def perr (ε : ℝ) : ℝ := 3 * ε / (2 * (2 + ε))

theorem coeff_identity (q : ℝ) : cI q + 3 * cX q = 1 := by unfold cI cX; ring

theorem coeff_pauli {q : ℝ} (hq : q ≠ 0) : cI q - cX q = 1 / q := by
  unfold cI cX; field_simp; ring

theorem cI_pos {q : ℝ} (h0 : 0 < q) : 0 < cI q := by unfold cI; positivity

theorem cX_nonpos {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) : cX q ≤ 0 := by
  unfold cX
  have : 1 ≤ 1 / q := by rw [le_div_iff₀ h0]; linarith
  linarith

/-- Content: the X coefficient is negative for every proper noise rate. -/
theorem cX_neg {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : cX q < 0 := by
  unfold cX
  have : 1 < 1 / q := by rw [lt_div_iff₀ h0]; linarith
  linarith

theorem abs_coeff_sum {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    |cI (1 - ε)| + 3 * |cX (1 - ε)| = gam ε := by
  have hq : 0 < 1 - ε := by linarith
  rw [abs_of_pos (cI_pos hq), abs_of_nonpos (cX_nonpos hq (by linarith))]
  unfold cI cX gam; field_simp; ring

theorem perr_eq {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) : 3 * |cX (1 - ε)| / gam ε = perr ε := by
  have hq : 0 < 1 - ε := by linarith
  rw [abs_of_nonpos (cX_nonpos hq (by linarith))]
  unfold cX gam perr
  have h2 : (2 + ε) ≠ 0 := by linarith
  have h3 : (1 - ε) ≠ 0 := by linarith
  field_simp; ring

/-- Coefficient of a single-qubit Pauli (0 = I, 1 = X, 2 = Y, 3 = Z). -/
noncomputable def coeff (q : ℝ) (a : Fin 4) : ℝ := if a = 0 then cI q else cX q

/-- Commutation sign of two single-qubit Paulis. -/
def chi (a b : Fin 4) : ℝ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

theorem coeff_action {q : ℝ} (hq : q ≠ 0) (b : Fin 4) :
    ∑ a, coeff q a * chi a b = if b = 0 then 1 else 1 / q := by
  have h1 := coeff_identity q
  have h2 := coeff_pauli hq
  rw [one_div] at h2
  fin_cases b <;> simp [Fin.sum_univ_four, coeff, chi] <;> linarith

theorem abs_coeff_four {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    ∑ a, |coeff (1 - ε) a| = gam ε := by
  rw [← abs_coeff_sum h0 h1]; simp [Fin.sum_univ_four, coeff]; ring

/-- Weight of an n-qubit Pauli string. -/
def weight {n : ℕ} (σ : Fin n → Fin 4) : ℕ := (univ.filter (fun i => σ i ≠ 0)).card

theorem string_action {n : ℕ} {q : ℝ} (hq : q ≠ 0) (σ : Fin n → Fin 4) :
    ∑ E : Fin n → Fin 4, (∏ i, coeff q (E i)) * (∏ i, chi (E i) (σ i)) = (1 / q) ^ weight σ := by
  have : ∀ E : Fin n → Fin 4, (∏ i, coeff q (E i)) * (∏ i, chi (E i) (σ i))
      = ∏ i, coeff q (E i) * chi (E i) (σ i) := fun E => (prod_mul_distrib).symm
  simp_rw [this]
  rw [← Fintype.prod_sum (fun i a => coeff q a * chi a (σ i))]
  simp_rw [coeff_action hq]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  rfl

theorem string_abs_sum {n : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    ∑ E : Fin n → Fin 4, |∏ i, coeff (1 - ε) (E i)| = gam ε ^ n := by
  simp_rw [abs_prod]
  rw [← Fintype.prod_sum (fun _ a => |coeff (1 - ε) a|)]
  simp [abs_coeff_four h0 h1]

theorem hs_factor_le {n : ℕ} {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) (σ : Fin n → Fin 4) :
    (1 / q) ^ weight σ ≤ (1 / q) ^ n := by
  have : 1 ≤ 1 / q := by rw [le_div_iff₀ h0]; linarith
  apply pow_le_pow_right₀ this
  unfold weight
  exact (card_filter_le _ _).trans (by simp)

theorem ghz_factor {n : ℕ} (q : ℝ) (σ : Fin n → Fin 4) (h : ∀ i, σ i ≠ 0) :
    (1 / q) ^ weight σ = (1 / q) ^ n := by
  unfold weight; rw [filter_true_of_mem (fun i _ => h i)]; simp

theorem class_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (a P : ι → ℝ) (hP : ∀ i, |a i| = P i)
    {r : ι} (hr : r ∈ s) : 2 * P r - ∑ i ∈ s, P i ≤ |∑ i ∈ s, a i| := by
  rw [← add_sum_erase s a hr, ← add_sum_erase s P hr]
  have h1 : |∑ i ∈ s.erase r, a i| ≤ ∑ i ∈ s.erase r, P i :=
    (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl (fun i _ => hP i)))
  have h2 := abs_sub_abs_le_abs_sub (a r) (-∑ i ∈ s.erase r, a i)
  rw [abs_neg, sub_neg_eq_add, hP r] at h2
  linarith

theorem syndrome_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (cls : ι → κ) (rep : κ → ι) (hrep : ∀ k, cls (rep k) = k) (a P : ι → ℝ) (hP : ∀ i, |a i| = P i) :
    2 * ∑ k, P (rep k) - ∑ i, P i ≤ ∑ k, |∑ i ∈ univ.filter (fun i => cls i = k), a i| := by
  have hf : ∑ k, ∑ i ∈ univ.filter (fun i => cls i = k), P i = ∑ i, P i :=
    sum_fiberwise univ cls P
  rw [← hf, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  exact class_bound _ a P hP (by simp [hrep k])

theorem card_heavy_le {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ i, 0 ≤ P i) (t : ℝ) :
    ((univ.filter (fun i => t ≤ P i)).card : ℝ) * t ≤ ∑ i, P i := by
  calc ((univ.filter (fun i => t ≤ P i)).card : ℝ) * t
      = ∑ i ∈ univ.filter (fun i => t ≤ P i), t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ univ.filter (fun i => t ≤ P i), P i := sum_le_sum (fun i hi => (mem_filter.1 hi).2)
    _ ≤ ∑ i, P i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hP i)

/-- Union bound of the random-coding step: histories of probability at least t, each with at most
`card {h' | P h' ≥ P h}` competitors of collision probability at most c, fail with total weight at most c/t. -/
theorem union_bound {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ i, 0 ≤ P i) (hsum : ∑ i, P i = 1)
    (T : Finset ι) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (hT : ∀ h ∈ T, t ≤ P h) :
    ∑ h ∈ T, P h * (univ.filter (fun i => P h ≤ P i)).card * c ≤ c / t := by
  have hcard : (T.card : ℝ) * t ≤ 1 := by
    calc (T.card : ℝ) * t = ∑ h ∈ T, t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ T, P h := sum_le_sum hT
      _ ≤ ∑ i, P i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hP i)
      _ = 1 := hsum
  calc ∑ h ∈ T, P h * (univ.filter (fun i => P h ≤ P i)).card * c
      ≤ ∑ h ∈ T, c := by
        apply sum_le_sum; intro h _
        have := card_heavy_le P hP (P h)
        rw [hsum, mul_comm] at this
        nlinarith
    _ = T.card * c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ c / t := by rw [le_div_iff₀ ht]; nlinarith

theorem collision_le {m : ℕ} (hm : 1 ≤ m) : (2 : ℝ) ^ m / (4 ^ m - 1) ≤ (4 / 3) / 2 ^ m := by
  have hx : (2 : ℝ) ≤ 2 ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have h4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4, div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith

theorem avg_member_le {x : ℝ} (hx : 2 ≤ x) :
    (1 + (x ^ 2 - 2) * ((x - 1) / (x ^ 2 - 1))) / (x ^ 2 - 1) ≤ x / (x ^ 2 - 1) := by
  have hd : 0 < x ^ 2 - 1 := by nlinarith
  rw [div_le_div_iff_of_pos_right hd, ← sub_nonneg]
  have hx1 : x ^ 2 - 1 ≠ 0 := hd.ne'
  have : x - (1 + (x ^ 2 - 2) * ((x - 1) / (x ^ 2 - 1))) = (x - 1) / (x ^ 2 - 1) := by
    field_simp; ring
  rw [this]; exact div_nonneg (by linarith) hd.le


/-! ### Amplitude damping (Proposition 6)

The inverse of amplitude damping acts on Bloch coordinates by z ↦ (z − g)/(1 − g) and x ↦ x/√(1 − g). It equals
(1/(1 − g)) times phase damping (z ↦ z, x ↦ √(1 − g) x) minus g/(1 − g) times the reset to |0⟩ (Bloch z = 1, x = 0). -/

theorem ad_decomp_z {g : ℝ} (hg : g < 1) (z : ℝ) : 1 / (1 - g) * z - g / (1 - g) * 1 = (z - g) / (1 - g) := by
  have : (1 - g) ≠ 0 := by linarith
  field_simp

theorem ad_decomp_x {g : ℝ} (h0 : 0 ≤ g) (hg : g < 1) (x : ℝ) :
    1 / (1 - g) * (Real.sqrt (1 - g) * x) - g / (1 - g) * 0 = x / Real.sqrt (1 - g) := by
  have hp : 0 < 1 - g := by linarith
  have hs : 0 < Real.sqrt (1 - g) := Real.sqrt_pos.2 hp
  have hsq : Real.sqrt (1 - g) * Real.sqrt (1 - g) = 1 - g := Real.mul_self_sqrt hp.le
  calc 1 / (1 - g) * (Real.sqrt (1 - g) * x) - g / (1 - g) * 0 = Real.sqrt (1 - g) * x / (1 - g) := by ring
    _ = Real.sqrt (1 - g) * x / (Real.sqrt (1 - g) * Real.sqrt (1 - g)) := by rw [hsq]
    _ = x / Real.sqrt (1 - g) := mul_div_mul_left _ _ hs.ne'

/-- The coefficient sum of the decomposition, and the trace norm of the inverse applied to |1⟩⟨1|,
whose eigenvalues are 1/(1 − g) and −g/(1 − g). -/
theorem ad_excited_norm {g : ℝ} (h0 : 0 ≤ g) (hg : g < 1) :
    |1 / (1 - g)| + |-(g / (1 - g))| = (1 + g) / (1 - g) := by
  have hp : 0 < 1 - g := by linarith
  rw [abs_of_pos (by positivity), abs_neg, abs_of_nonneg (div_nonneg h0 hp.le)]
  field_simp

/-- The lower and upper bounds of Proposition 6 differ by the constant factor 1 + g. -/
theorem ad_bounds_ratio {g : ℝ} (h0 : 0 ≤ g) (hg : g < 1) (n : ℕ) :
    ((1 + g) / (1 - g)) ^ n / (1 + g) = ((1 + g) / (1 - g)) ^ n * (1 / (1 + g)) ∧
    ((1 + g) / (1 - g)) ^ (n + 1) / (1 + g) = ((1 + g) / (1 - g)) ^ n / (1 - g) := by
  have hp : (1 - g) ≠ 0 := by linarith
  have hq : (1 + g) ≠ 0 := by linarith
  refine ⟨by ring, ?_⟩
  rw [pow_succ]; field_simp

/-- Content: for g > 0 the trace norm (1 + g)/(1 − g) exceeds the Pauli scale 1/(1 − g). -/
theorem ad_norm_gt {g : ℝ} (h0 : 0 < g) (hg : g < 1) : 1 / (1 - g) < (1 + g) / (1 - g) := by
  have hp : 0 < 1 - g := by linarith
  exact div_lt_div_of_pos_right (by linarith) hp

/-- The hypotheses of the coefficient theorems are satisfiable. -/
theorem hyp_satisfiable : (0 : ℝ) ≤ 1 / 10 ∧ (1 / 10 : ℝ) < 1 ∧ cX (1 - 1 / 10) < 0 :=
  ⟨by norm_num, by norm_num, cX_neg (by norm_num) (by norm_num)⟩

end MitigationExponent
