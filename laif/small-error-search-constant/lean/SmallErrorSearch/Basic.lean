import Mathlib

/-!
# Small-error search: the Christoffel number of the uniform grid at the point `0`

For the uniform measure on `{1, …, N}` let `φ_j` be the orthonormal polynomials. The square of `φ_j(0)` is
`phi0sq N j = (2j+1)/N ∏_{i=1}^{j} (N+i)/(N-i)`, and `K N d = ∑_{j ≤ d} phi0sq N j`.

* `K_closed`: `K N d = P N d - 1` with `P N d = ∏_{i=1}^{d+1} (N+i)/(N+1-i)`.
* `P_le_exp`: `P N d ≤ exp ((d+1)^2 / (N-d))`.
* `christoffel_of_cert`: a weight vector that reproduces `p(0)` for every polynomial of degree at most `d` gives
  `q(0)^2 ≤ K N d ∑_k q(k)^2`, once its squared norm is at most `K N d`.
* `or_degree_lower`: the same bound for the approximation of OR, `(1 - ε)^2 ≤ N (P N d - 1) ε^2`.
* `search_lower_bound`: a real polynomial of degree at most `d < N` with `r(0) = 1` and `|r(k)| ≤ √ε` on
  `{1, …, N}` forces `1/ε ≤ N (P N d - 1) < N exp ((d+1)^2/(N-d))`, assuming `ChristoffelBound N d`.
-/

open Finset Real Polynomial

namespace SmallErrorSearch

/-- `φ_j(0)^2` for the orthonormal polynomials of the uniform measure on `{1, …, N}`. -/
noncomputable def phi0sq (N j : ℕ) : ℝ :=
  (2 * j + 1) / N * ∏ i ∈ range j, ((N : ℝ) + (i + 1)) / ((N : ℝ) - (i + 1))

/-- The Christoffel sum `K_d = ∑_{j ≤ d} φ_j(0)^2`. -/
noncomputable def K (N d : ℕ) : ℝ := ∑ j ∈ range (d + 1), phi0sq N j

/-- `P N d = ∏_{i=1}^{d+1} (N+i)/(N+1-i)`. -/
noncomputable def P (N d : ℕ) : ℝ := ∏ i ∈ range (d + 1), ((N : ℝ) + (i + 1)) / ((N : ℝ) - i)

noncomputable def num (N n : ℕ) : ℝ := ∏ i ∈ range n, ((N : ℝ) + (i + 1))
noncomputable def den (N n : ℕ) : ℝ := ∏ i ∈ range n, ((N : ℝ) - i)

lemma den_pos {N n : ℕ} (h : n ≤ N) : 0 < den N n := by
  unfold den
  apply prod_pos
  intro i hi
  have : (i : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (mem_range.mp hi) h)
  linarith

lemma den_succ' (N n : ℕ) : den N (n + 1) = (∏ i ∈ range n, ((N : ℝ) - (i + 1))) * N := by
  unfold den
  rw [prod_range_succ']
  push_cast
  simp

lemma num_succ (N n : ℕ) : num N (n + 1) = num N n * ((N : ℝ) + (n + 1)) := by
  unfold num; rw [prod_range_succ]

lemma den_succ (N n : ℕ) : den N (n + 1) = den N n * ((N : ℝ) - n) := by
  unfold den; rw [prod_range_succ]

lemma phi0sq_eq {N j : ℕ} : phi0sq N j = (2 * j + 1) * num N j / den N (j + 1) := by
  unfold phi0sq num
  rw [den_succ', prod_div_distrib]
  ring

lemma P_eq (N d : ℕ) : P N d = num N (d + 1) / den N (d + 1) := by
  unfold P num den; rw [prod_div_distrib]

/-- Telescoped closed form of the Christoffel sum. -/
theorem K_closed {N d : ℕ} (h : d < N) : K N d = P N d - 1 := by
  induction d with
  | zero =>
    have hN : (N : ℝ) ≠ 0 := by have : 0 < N := by omega
                                positivity
    rw [K, P, zero_add, sum_range_one, prod_range_one, phi0sq, prod_range_zero]
    push_cast
    field_simp
    ring
  | succ d ih =>
    have ih' := ih (by omega)
    rw [K, sum_range_succ, ← K, ih', phi0sq_eq, P_eq, P_eq, num_succ N (d + 1), den_succ N (d + 1)]
    have h1 : 0 < den N (d + 1) := den_pos (by omega)
    have h3 : (0 : ℝ) < N - ((d + 1 : ℕ) : ℝ) := by
      have : ((d + 1 : ℕ) : ℝ) < N := by exact_mod_cast h
      linarith
    field_simp
    push_cast
    ring

lemma sum_odd (n : ℕ) : ∑ i ∈ range n, (2 * (i : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Explicit size bound. -/
theorem P_le_exp {N d : ℕ} (h : d < N) : P N d ≤ exp (((d : ℝ) + 1) ^ 2 / ((N : ℝ) - d)) := by
  have hdN : (d : ℝ) < N := by exact_mod_cast h
  have hND : (0 : ℝ) < N - d := by linarith
  have key : ∀ i ∈ range (d + 1),
      ((N : ℝ) + (i + 1)) / ((N : ℝ) - i) ≤ exp ((2 * i + 1) / ((N : ℝ) - d)) := by
    intro i hi
    have hid : (i : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hpos : (0 : ℝ) < N - i := by linarith
    have e1 : ((N : ℝ) + (i + 1)) / ((N : ℝ) - i) = 1 + (2 * i + 1) / ((N : ℝ) - i) := by
      field_simp; ring
    have e2 : (2 * (i : ℝ) + 1) / ((N : ℝ) - i) ≤ (2 * i + 1) / ((N : ℝ) - d) :=
      div_le_div_of_nonneg_left (by positivity) hND (by linarith)
    have e3 := add_one_le_exp ((2 * (i : ℝ) + 1) / ((N : ℝ) - d))
    rw [e1]; linarith
  have hnn : ∀ i ∈ range (d + 1), 0 ≤ ((N : ℝ) + (i + 1)) / ((N : ℝ) - i) := by
    intro i hi
    have hid : (i : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
    apply div_nonneg <;> [positivity; linarith]
  calc P N d ≤ ∏ i ∈ range (d + 1), exp ((2 * (i : ℝ) + 1) / ((N : ℝ) - d)) :=
        Finset.prod_le_prod₀ hnn key
    _ = exp (∑ i ∈ range (d + 1), (2 * (i : ℝ) + 1) / ((N : ℝ) - d)) := (exp_sum _ _).symm
    _ = exp (((d : ℝ) + 1) ^ 2 / ((N : ℝ) - d)) := by
        rw [← sum_div, sum_odd]; push_cast; ring_nf

/-- `q(0)^2 ≤ K_d ∑_{k=1}^N q(k)^2` for every real polynomial of degree at most `d` (Christoffel bound). -/
def ChristoffelBound (N d : ℕ) : Prop :=
  ∀ q : ℝ[X], q.natDegree ≤ d → (q.eval 0) ^ 2 ≤ K N d * ∑ k ∈ Icc 1 N, (q.eval (k : ℝ)) ^ 2

/-- A reproducing weight vector certifies the Christoffel bound. -/
theorem christoffel_of_cert {N d : ℕ} (w : ℕ → ℝ)
    (hw : ∀ m ≤ d, ∑ k ∈ Icc 1 N, w k * (k : ℝ) ^ m = if m = 0 then 1 else 0)
    (hK : ∑ k ∈ Icc 1 N, w k ^ 2 ≤ K N d) : ChristoffelBound N d := by
  intro q hq
  have hrep : q.eval 0 = ∑ k ∈ Icc 1 N, w k * q.eval (k : ℝ) := by
    have he : ∀ x : ℝ, q.eval x = ∑ m ∈ range (d + 1), q.coeff m * x ^ m := fun x =>
      eval_eq_sum_range' (by omega) x
    rw [← coeff_zero_eq_eval_zero]
    simp_rw [he, mul_sum]
    rw [sum_comm]
    have hm : ∀ m ∈ range (d + 1), ∑ k ∈ Icc 1 N, w k * (q.coeff m * (k : ℝ) ^ m)
        = q.coeff m * (if m = 0 then 1 else 0) := by
      intro m hm
      rw [← hw m (Nat.lt_succ_iff.mp (mem_range.mp hm)), mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [sum_congr rfl hm]
    simp
  calc (q.eval 0) ^ 2 = (∑ k ∈ Icc 1 N, w k * q.eval (k : ℝ)) ^ 2 := by rw [hrep]
    _ ≤ (∑ k ∈ Icc 1 N, w k ^ 2) * ∑ k ∈ Icc 1 N, (q.eval (k : ℝ)) ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ K N d * ∑ k ∈ Icc 1 N, (q.eval (k : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hK (sum_nonneg fun _ _ => sq_nonneg _)

/-- A polynomial with `r(0) = 1` and `|r| ≤ δ` on `{1, …, N}` has `1 ≤ N K_d δ^2`. -/
theorem poly_bound {N d : ℕ} (hC : ChristoffelBound N d) {r : ℝ[X]} (hr : r.natDegree ≤ d)
    (h0 : r.eval 0 = 1) {δ : ℝ} (hk : ∀ k ∈ Icc 1 N, |r.eval (k : ℝ)| ≤ δ) :
    1 ≤ N * K N d * δ ^ 2 := by
  have h := hC r hr
  rw [h0, one_pow] at h
  have hs : ∑ k ∈ Icc 1 N, (r.eval (k : ℝ)) ^ 2 ≤ N * δ ^ 2 := by
    have : ∀ k ∈ Icc 1 N, (r.eval (k : ℝ)) ^ 2 ≤ δ ^ 2 := fun k hk' => by
      have h1 := hk k hk'
      have h2 := abs_nonneg (r.eval (k : ℝ))
      nlinarith [sq_abs (r.eval (k : ℝ))]
    calc _ ≤ ∑ k ∈ Icc 1 N, δ ^ 2 := sum_le_sum this
      _ = N * δ ^ 2 := by simp
  have h1 := hC (C 1) (by simp)
  simp only [eval_C, one_pow, sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
  have hK : 0 ≤ K N d := by
    by_contra hneg
    push Not at hneg
    have : K N d * ((N + 1 - 1 : ℕ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
    simp at this h1
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hs hK]

/-- A polynomial of degree at most `d` bounded by `δ` on `{1, …, N}` has `r(0)^2 ≤ N K_d δ^2`. -/
theorem eval_zero_sq_le {N d : ℕ} (hC : ChristoffelBound N d) {r : ℝ[X]} (hr : r.natDegree ≤ d) {δ : ℝ}
    (hk : ∀ k ∈ Icc 1 N, |r.eval (k : ℝ)| ≤ δ) : (r.eval 0) ^ 2 ≤ N * K N d * δ ^ 2 := by
  have h := hC r hr
  have hs : ∑ k ∈ Icc 1 N, (r.eval (k : ℝ)) ^ 2 ≤ N * δ ^ 2 := by
    have : ∀ k ∈ Icc 1 N, (r.eval (k : ℝ)) ^ 2 ≤ δ ^ 2 := fun k hk' => by
      have h1 := hk k hk'
      have h2 := abs_nonneg (r.eval (k : ℝ))
      nlinarith [sq_abs (r.eval (k : ℝ))]
    calc _ ≤ ∑ k ∈ Icc 1 N, δ ^ 2 := sum_le_sum this
      _ = N * δ ^ 2 := by simp
  have h1 := hC (C 1) (by simp)
  simp only [eval_C, one_pow, sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
  have hK : 0 ≤ K N d := by
    by_contra hneg
    push Not at hneg
    have : K N d * ((N + 1 - 1 : ℕ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
    simp at this h1
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hs hK]

/-- Approximate degree of OR, lower bound: a polynomial of degree `d < N` with `|q(0)| ≤ ε` and `|q(k) - 1| ≤ ε` on
`{1, …, N}` (so `r = 1 - q` has `r(0) ≥ 1 - ε` and `|r(k)| ≤ ε`) forces `(1 - ε)^2 ≤ N (P_{d+1} - 1) ε^2`. -/
theorem or_degree_lower {N d : ℕ} (hd : d < N) (hC : ChristoffelBound N d) {r : ℝ[X]}
    (hr : r.natDegree ≤ d) {ε : ℝ} (hε : ε < 1) (h0 : 1 - ε ≤ r.eval 0)
    (hk : ∀ k ∈ Icc 1 N, |r.eval (k : ℝ)| ≤ ε) : (1 - ε) ^ 2 ≤ N * (P N d - 1) * ε ^ 2 := by
  have h := eval_zero_sq_le hC hr hk
  rw [K_closed hd] at h
  have h1 : 0 ≤ 1 - ε := by linarith
  calc (1 - ε) ^ 2 ≤ (r.eval 0) ^ 2 := pow_le_pow_left₀ h1 h0 2
    _ ≤ _ := h

/-- Lower-bound core: `1/ε ≤ N (P_{d+1} - 1) < N exp((d+1)^2/(N-d))`. -/
theorem search_lower_bound {N d : ℕ} (hd : d < N) (hC : ChristoffelBound N d) {r : ℝ[X]}
    (hr : r.natDegree ≤ d) (h0 : r.eval 0 = 1) {ε : ℝ} (hε : 0 < ε)
    (hk : ∀ k ∈ Icc 1 N, |r.eval (k : ℝ)| ≤ √ε) :
    1 / ε ≤ N * (P N d - 1) ∧ 1 / ε < N * exp (((d : ℝ) + 1) ^ 2 / ((N : ℝ) - d)) := by
  have h := poly_bound hC hr h0 hk
  rw [sq_sqrt hε.le] at h
  have h1 : 1 / ε ≤ N * K N d := by rw [div_le_iff₀ hε]; linarith
  rw [K_closed hd] at h1
  refine ⟨h1, ?_⟩
  have hP := P_le_exp hd
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  calc 1 / ε ≤ N * (P N d - 1) := h1
    _ < N * P N d := by nlinarith
    _ ≤ N * exp (((d : ℝ) + 1) ^ 2 / ((N : ℝ) - d)) := mul_le_mul_of_nonneg_left hP hN.le

/-! ## Non-vacuity: an instance of the Christoffel bound with the exact constant -/

/-- Reproducing weights for `N = 8`, `d = 2` (the kernel `K_2(k, 0)`). -/
noncomputable def w8 (k : ℕ) : ℝ := ([0, 63, 27, 1, -15, -21, -17, -3, 21].getD k 0 : ℝ) / 56

lemma K_8_2 : K 8 2 = 109 / 56 := by
  simp [K, phi0sq, sum_range_succ, prod_range_succ]; norm_num

theorem christoffel_8_2 : ChristoffelBound 8 2 := by
  have hI : Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide
  apply christoffel_of_cert w8
  · intro m hm
    interval_cases m <;> simp [hI, w8] <;> norm_num
  · rw [K_8_2, hI]; simp [w8]; norm_num

/-- The hypotheses of `search_lower_bound` can hold, and its conclusion excludes small `ε`. -/
theorem search_lower_bound_content :
    ChristoffelBound 8 2 ∧ ¬ (1 / (1 / 100 : ℝ) ≤ 8 * (P 8 2 - 1)) := by
  refine ⟨christoffel_8_2, ?_⟩
  rw [← K_closed (by norm_num), K_8_2]; norm_num

/-- The conclusion of `or_degree_lower` fails for `N = 8`, `d = 2`, `ε = 1/10`, so it has content. -/
theorem or_degree_lower_content : ¬ ((1 - 1 / 10 : ℝ) ^ 2 ≤ 8 * (P 8 2 - 1) * (1 / 10) ^ 2) := by
  rw [← K_closed (by norm_num), K_8_2]; norm_num

end SmallErrorSearch
