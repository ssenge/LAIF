import Mathlib

/-!
# One-sided testing of tree tensor network states: scalar steps of the lower bound

`T q r a` is the total weight `∑ q(y₁)⋯q(y_r)` over strictly decreasing sequences
`a > y₁ > ⋯ > y_r` of letters, and `S q a = ∑_{b < a} q b`. The bound `T q r a ≤ S q a ^ r / r!`
gives the probability that `r` fixed positions carry strictly decreasing tail letters.
The remaining lemmas turn the per-edge rejection bound into the copy lower bound.
-/

namespace TTNSTest

open Finset

/-- Total weight of strictly decreasing sequences of length `r` with letters below `a`. -/
noncomputable def T (q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | r + 1, a => ∑ b ∈ range a, q b * T q r b

/-- Total weight of the letters below `a`. -/
noncomputable def S (q : ℕ → ℝ) (a : ℕ) : ℝ := ∑ b ∈ range a, q b

lemma S_nonneg {q : ℕ → ℝ} (hq : ∀ b, 0 ≤ q b) (a : ℕ) : 0 ≤ S q a :=
  sum_nonneg fun b _ => hq b

/-- Tangent line bound: `(r+1) y^r (x - y) ≤ x^(r+1) - y^(r+1)` for `0 ≤ y ≤ x`. -/
lemma tangent_le {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (r : ℕ) :
    (r + 1) * y ^ r * (x - y) ≤ x ^ (r + 1) - y ^ (r + 1) := by
  have h := Commute.geom_sum₂_mul (Commute.all x y) (r + 1)
  rw [← h]
  have hterm : ∀ i ∈ range (r + 1), y ^ r ≤ x ^ i * y ^ (r + 1 - 1 - i) := by
    intro i hi
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
    calc y ^ r = y ^ i * y ^ (r - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      _ ≤ x ^ i * y ^ (r - i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hxy i) (pow_nonneg hy _)
      _ = x ^ i * y ^ (r + 1 - 1 - i) := by simp
  have hsum : (r + 1 : ℝ) * y ^ r ≤ ∑ i ∈ range (r + 1), x ^ i * y ^ (r + 1 - 1 - i) := by
    have := sum_le_sum hterm
    simpa [mul_comm] using this
  exact mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hxy)

lemma T_nonneg {q : ℕ → ℝ} (hq : ∀ b, 0 ≤ q b) : ∀ r a, 0 ≤ T q r a
  | 0, _ => by simp [T]
  | r + 1, a => sum_nonneg fun b _ => mul_nonneg (hq b) (T_nonneg hq r b)

/-- Weight of strictly decreasing sequences: `T q r a ≤ S q a ^ r / r!`. -/
theorem T_le {q : ℕ → ℝ} (hq : ∀ b, 0 ≤ q b) : ∀ r a, T q r a ≤ S q a ^ r / r.factorial
  | 0, _ => by simp [T]
  | r + 1, a => by
    have ih := T_le hq r
    have hfr : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    have key : ∀ a, ∑ b ∈ range a, q b * (S q b ^ r / r.factorial)
        ≤ S q a ^ (r + 1) / (r + 1).factorial := by
      intro a
      induction a with
      | zero => simp [S]
      | succ a iha =>
        rw [sum_range_succ]
        have hS : S q (a + 1) = S q a + q a := by simp [S, sum_range_succ]
        have ht := tangent_le (x := S q a + q a) (S_nonneg hq a) (by linarith [hq a]) r
        rw [hS]
        have hfac : ((r + 1).factorial : ℝ) = (r + 1) * r.factorial := by
          push_cast [Nat.factorial_succ]; ring
        rw [hfac]
        have h1 : q a * (S q a ^ r / r.factorial)
            ≤ ((S q a + q a) ^ (r + 1) - S q a ^ (r + 1)) / ((r + 1) * r.factorial) := by
          rw [le_div_iff₀ (by positivity)]
          have : q a * (S q a ^ r / r.factorial) * ((r + 1) * r.factorial)
              = (r + 1) * S q a ^ r * (S q a + q a - S q a) := by field_simp; ring
          rw [this]; exact ht
        have h2 : S q a ^ (r + 1) / (r + 1).factorial
            = S q a ^ (r + 1) / ((r + 1) * r.factorial) := by rw [hfac]
        rw [h2] at iha
        calc _ ≤ S q a ^ (r + 1) / ((r + 1) * r.factorial)
                + ((S q a + q a) ^ (r + 1) - S q a ^ (r + 1)) / ((r + 1) * r.factorial) :=
              add_le_add iha h1
          _ = _ := by ring
    calc T q (r + 1) a = ∑ b ∈ range a, q b * T q r b := rfl
      _ ≤ ∑ b ∈ range a, q b * (S q b ^ r / r.factorial) :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih b) (hq b)
      _ ≤ _ := key a

/-- Content of `T_le`: two letters of weight one below `3` give three decreasing pairs, and the
bound `3²/2!` is attained up to the diagonal. -/
lemma T_example : T (fun _ => 1) 2 3 = 3 ∧ S (fun _ => 1) 3 ^ 2 / (2 : ℕ).factorial = 9 / 2 := by
  constructor
  · simp [T, sum_range_succ]; norm_num
  · simp [S, Nat.factorial]; norm_num

/-- Edge rejection bound: `C(N,r) δ^r / r! ≤ (N δ)^r / (r!)²`. -/
lemma edge_le (N r : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (N.choose r : ℝ) * δ ^ r / r.factorial ≤ ((N : ℝ) * δ) ^ r / (r.factorial : ℝ) ^ 2 := by
  have hc := Nat.choose_le_pow_div (α := ℝ) r N
  have hfr : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  rw [div_le_div_iff₀ hfr (by positivity), mul_pow]
  have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ δ ^ r * (r.factorial) ^ 2)
  calc (N.choose r : ℝ) * δ ^ r * (r.factorial : ℝ) ^ 2
      = (N.choose r : ℝ) * (δ ^ r * (r.factorial) ^ 2) := by ring
    _ ≤ (N : ℝ) ^ r / r.factorial * (δ ^ r * (r.factorial) ^ 2) := this
    _ = (N : ℝ) ^ r * δ ^ r * r.factorial := by field_simp

/-- `(r/e)^r ≤ r!`. -/
lemma pow_div_exp_le_factorial (r : ℕ) : ((r : ℝ) / Real.exp 1) ^ r ≤ r.factorial := by
  have h := Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
  have hfr : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ hfr] at h
  linarith [mul_comm (Real.exp (r : ℝ)) (r.factorial : ℝ)]

/-- Per-edge step of `lower_bound`: under the same condition on `N`,
`C(N, r) δ^r / r! ≤ 1/(4m)` with `δ = 4ε²/m`. -/
theorem edge_q_le {m r N : ℕ} {ε : ℝ} (hm : 1 ≤ m) (hr : 2 ≤ r) (hε : 0 < ε)
    (hN : (N : ℝ) ≤ (m : ℝ) ^ (1 - (r : ℝ)⁻¹) * r ^ 2 / (8 * Real.exp 1 ^ 2 * ε ^ 2)) :
    (N.choose r : ℝ) * (4 * ε ^ 2 / m) ^ r / r.factorial ≤ 1 / (4 * m) := by
  set δ : ℝ := 4 * ε ^ 2 / m with hδdef
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 ≤ δ := by positivity
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set t : ℝ := (m : ℝ) ^ ((r : ℝ)⁻¹) with htdef
  have htpos : 0 < t := Real.rpow_pos_of_pos hmpos _
  have htr : t ^ r = m := Real.rpow_inv_natCast_pow hmpos.le (by omega)
  have hm1 : (m : ℝ) ^ (1 - (r : ℝ)⁻¹) = m / t := by
    rw [Real.rpow_sub hmpos, Real.rpow_one]
  set u : ℝ := (r : ℝ) / Real.exp 1 with hudef
  have hupos : 0 < u := by positivity
  -- μ = N δ ≤ u² / (2 t)
  have hμ : (N : ℝ) * δ ≤ u ^ 2 / 2 / t := by
    rw [hm1] at hN
    rw [hδdef, hudef]
    calc (N : ℝ) * (4 * ε ^ 2 / m)
        ≤ (m / t * r ^ 2 / (8 * Real.exp 1 ^ 2 * ε ^ 2)) * (4 * ε ^ 2 / m) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = ((r : ℝ) / Real.exp 1) ^ 2 / 2 / t := by field_simp; ring
  have hμ0 : 0 ≤ (N : ℝ) * δ := by positivity
  have hμr : ((N : ℝ) * δ) ^ r ≤ u ^ (2 * r) / 2 ^ r / m := by
    calc ((N : ℝ) * δ) ^ r ≤ (u ^ 2 / 2 / t) ^ r := pow_le_pow_left₀ hμ0 hμ r
      _ = u ^ (2 * r) / 2 ^ r / m := by rw [div_pow, div_pow, htr, ← pow_mul]
  have h2r : (4 : ℝ) ≤ 2 ^ r := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
  -- (r/e)^(2r) ≤ (r!)^2
  have hfr : u ^ r ≤ r.factorial := pow_div_exp_le_factorial r
  have hf2 : u ^ (2 * r) ≤ (r.factorial : ℝ) ^ 2 := by
    rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hfr 2
  -- q := (Nδ)^r/(r!)^2 ≤ 1/(4m)
  have hq : ((N : ℝ) * δ) ^ r / (r.factorial : ℝ) ^ 2 ≤ 1 / (4 * m) := by
    have hF : 0 < (r.factorial : ℝ) ^ 2 := by positivity
    have hU : 0 < u ^ (2 * r) := by positivity
    rw [div_le_div_iff₀ hF (by positivity)]
    calc ((N : ℝ) * δ) ^ r * (4 * m) ≤ u ^ (2 * r) / 2 ^ r / m * (4 * m) :=
          mul_le_mul_of_nonneg_right hμr (by positivity)
      _ = u ^ (2 * r) * (4 / 2 ^ r) := by field_simp
      _ ≤ u ^ (2 * r) * 1 := by
          apply mul_le_mul_of_nonneg_left _ hU.le
          rw [div_le_one (by positivity)]; exact h2r
      _ ≤ 1 * (r.factorial : ℝ) ^ 2 := by linarith
  exact (edge_le N r hδ).trans hq

/-- Main scalar step. Let `m` be the number of edges, `δ = 4ε²/m` the tail weight per edge and
`N` the number of copies. If `N ≤ m^(1 - 1/r) r² / (8 e² ε²)` then
`(1 - C(N,r) δ^r / r!)^m ≥ 3/4`, so the hard instance is accepted with probability at least `3/4`. -/
theorem lower_bound {m r N : ℕ} {ε : ℝ} (hm : 1 ≤ m) (hr : 2 ≤ r) (hε : 0 < ε)
    (hN : (N : ℝ) ≤ (m : ℝ) ^ (1 - (r : ℝ)⁻¹) * r ^ 2 / (8 * Real.exp 1 ^ 2 * ε ^ 2)) :
    3 / 4 ≤ (1 - (N.choose r : ℝ) * (4 * ε ^ 2 / m) ^ r / r.factorial) ^ m := by
  set δ : ℝ := 4 * ε ^ 2 / m with hδdef
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 ≤ δ := by positivity
  -- Bernoulli
  set q' : ℝ := (N.choose r : ℝ) * δ ^ r / r.factorial
  have hq'0 : 0 ≤ q' := by positivity
  have hq'q : q' ≤ 1 / (4 * m) := edge_q_le hm hr hε hN
  have hq'2 : q' ≤ 2 := by
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : 1 / (4 * (m : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -q') m
  have hmq : (m : ℝ) * q' ≤ 1 / 4 := by
    calc (m : ℝ) * q' ≤ m * (1 / (4 * m)) := mul_le_mul_of_nonneg_left hq'q hmpos.le
      _ = 1 / 4 := by field_simp
  calc (3 : ℝ) / 4 ≤ 1 + m * (-q') := by linarith
    _ ≤ (1 + -q') ^ m := hb
    _ = (1 - q') ^ m := by ring_nf

/-- The hypotheses of `lower_bound` hold with many copies: `m = 1`, `r = 2`, `ε = 1/100`, `N = 100`. -/
lemma lower_bound_sat :
    ((100 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) ^ (1 - ((2 : ℕ) : ℝ)⁻¹) * ((2 : ℕ) : ℝ) ^ 2
      / (8 * Real.exp 1 ^ 2 * (1 / 100) ^ 2) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  simp only [Nat.cast_one, Real.one_rpow, one_mul]
  rw [le_div_iff₀ (by positivity)]
  push_cast
  nlinarith

/-- Content: the acceptance bound can fail, so the condition on `N` matters (here it is below `3/4`). With `m = 1`,
`r = 2`, `ε² = 1/6` (so `δ = 2/3`) and `N = 4`, one gets `1 - C(4,2) δ²/2! = -1/3 < 1/2`. -/
lemma lower_bound_content :
    (1 - ((4 : ℕ).choose 2 : ℝ) * (4 * (1 / 6) / ((1 : ℕ) : ℝ)) ^ 2 / (2 : ℕ).factorial) ^ 1
      < 3 / 4 := by
  norm_num [Nat.choose, Nat.factorial]

end TTNSTest
