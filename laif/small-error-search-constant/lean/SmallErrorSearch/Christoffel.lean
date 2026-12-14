import Mathlib
import SmallErrorSearch.Basic

/-!
# The Christoffel bound for the uniform grid, for every `d < N`

Let `H(x) = ∏_{j=1}^{d} (x + j) ∏_{j=0}^{d} (N - j - x)`, a polynomial of degree `2d + 1` that vanishes at
`-d, …, -1` and at `N - d, …, N`. Its `(d+1)`-st backward difference
`F(x) = ∑_{i=0}^{d+1} (-1)^i C(d+1, i) H(x - i)` is the reproducing kernel of degree `d` at the point `0`, up to
the factor `-H(0)`. Summation by parts gives, for every function `p`,
`∑_{k=1}^{N} F(k) p(k) = ∑_{m=0}^{N} H(m) (-1)^{d+1} Δ^{d+1} p(m) - H(0) p(0)`.

* `wt_moment`: the weights `w_k = -F(k)/H(0)` reproduce `p(0)` for every `p` of degree at most `d`.
* `wt_sq_sum`: `∑_k w_k^2 = K N d`, using `F(0) = H(0) + (-1)^{d+1} H(-d-1)`.
* `christoffel`: `ChristoffelBound N d` for every `d < N`.
* `search_lower_bound_uncond`, `or_degree_lower_uncond`: the bounds of `Basic` with no extra hypothesis.
* `christoffel_sharp_8_2`: the constant `K 8 2` is attained, so the bound has content.
-/

open Finset Real Polynomial

namespace SmallErrorSearch

/-- `H(x) = ∏_{j=1}^{d} (x + j) ∏_{j=0}^{d} (N - j - x)`. -/
noncomputable def Hpoly (N d : ℕ) : ℝ[X] :=
  (∏ j ∈ range d, (X + C ((j : ℝ) + 1))) * ∏ j ∈ range (d + 1), (C ((N : ℝ) - j) - X)

/-- Evaluation of `Hpoly`. -/
noncomputable def Hf (N d : ℕ) (x : ℝ) : ℝ := (Hpoly N d).eval x

lemma Hf_eq (N d : ℕ) (x : ℝ) :
    Hf N d x = (∏ j ∈ range d, (x + ((j : ℝ) + 1))) * ∏ j ∈ range (d + 1), ((N : ℝ) - j - x) := by
  simp [Hf, Hpoly, eval_prod]

lemma natDegree_C_sub_X_le (a : ℝ) : (C a - X : ℝ[X]).natDegree ≤ 1 := by
  have := natDegree_sub_le (C a) (X : ℝ[X])
  rw [natDegree_C, natDegree_X] at this
  simpa using this

lemma natDegree_prod_left (d : ℕ) : (∏ j ∈ range d, (X + C ((j : ℝ) + 1))).natDegree ≤ d := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    have h := natDegree_mul_le (p := ∏ j ∈ range n, (X + C ((j : ℝ) + 1))) (q := X + C ((n : ℝ) + 1))
    rw [natDegree_X_add_C] at h
    omega

lemma natDegree_prod_right (N d : ℕ) : (∏ j ∈ range d, (C ((N : ℝ) - j) - X)).natDegree ≤ d := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    have h := natDegree_mul_le (p := ∏ j ∈ range n, (C ((N : ℝ) - j) - X)) (q := C ((N : ℝ) - n) - X)
    have h' := natDegree_C_sub_X_le ((N : ℝ) - n)
    omega

lemma Hpoly_natDegree (N d : ℕ) : (Hpoly N d).natDegree ≤ 2 * d + 1 := by
  have h := natDegree_mul_le (p := ∏ j ∈ range d, (X + C ((j : ℝ) + 1)))
    (q := ∏ j ∈ range (d + 1), (C ((N : ℝ) - j) - X))
  have h1 := natDegree_prod_left d
  have h2 := natDegree_prod_right N (d + 1)
  unfold Hpoly
  omega

lemma Hf_neg {N d j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ d) : Hf N d (-(j : ℝ)) = 0 := by
  rw [Hf_eq]
  apply mul_eq_zero_of_left
  have : ((j - 1 : ℕ) : ℝ) + 1 = j := by exact_mod_cast (show j - 1 + 1 = j by omega)
  exact prod_eq_zero (mem_range.mpr (show j - 1 < d by omega)) (by linarith)

lemma Hf_right {N d j : ℕ} (h : j ≤ d) : Hf N d ((N : ℝ) - j) = 0 := by
  rw [Hf_eq]
  apply mul_eq_zero_of_right
  exact prod_eq_zero (mem_range.mpr (show j < d + 1 by omega)) (by ring)

lemma fact_eq (d : ℕ) : ∏ j ∈ range d, ((j : ℝ) + 1) = d.factorial := by
  induction d with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

lemma prod_neg_succ (d : ℕ) : ∏ j ∈ range d, (-((j : ℝ) + 1)) = (-1) ^ d * d.factorial := by
  induction d with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, pow_succ, Nat.factorial_succ]; push_cast; ring

lemma Hf_zero (N d : ℕ) : Hf N d 0 = d.factorial * den N (d + 1) := by
  rw [Hf_eq]
  simp only [zero_add, sub_zero]
  rw [fact_eq, den]

lemma Hf_zero_pos {N d : ℕ} (hd : d < N) : 0 < Hf N d 0 := by
  rw [Hf_zero]
  have := den_pos (N := N) (n := d + 1) (by omega)
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  positivity

lemma Hf_top (N d : ℕ) : Hf N d (-((d + 1 : ℕ) : ℝ)) = (-1) ^ d * d.factorial * num N (d + 1) := by
  have h1 : ∏ j ∈ range d, (-((d + 1 : ℕ) : ℝ) + ((j : ℝ) + 1)) = (-1) ^ d * d.factorial := by
    rw [← prod_neg_succ, ← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have : ((d - 1 - j : ℕ) : ℝ) + j + 1 = d := by exact_mod_cast (show d - 1 - j + j + 1 = d by omega)
    push_cast
    linarith
  have h2 : ∏ j ∈ range (d + 1), ((N : ℝ) - j - -((d + 1 : ℕ) : ℝ)) = num N (d + 1) := by
    rw [num, ← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show d + 1 - 1 - j = d - j by omega]
    have : ((d - j : ℕ) : ℝ) + j = d := by exact_mod_cast (show d - j + j = d by omega)
    push_cast
    linarith
  rw [Hf_eq, h1, h2]

/-! ## The kernel `F` and summation by parts -/

/-- `F(x) = Δ^{d+1} H (x - d - 1)`, the `(d+1)`-st backward difference of `H` at `x`. -/
noncomputable def F (N d : ℕ) (x : ℝ) : ℝ :=
  (fwdDiff (1 : ℝ))^[d + 1] (Hf N d) (x - ((d + 1 : ℕ) : ℝ))

lemma F_sum (N d : ℕ) (x : ℝ) :
    F N d x = ∑ i ∈ range (d + 1 + 1), (-1 : ℝ) ^ i * ((d + 1).choose i : ℝ) * Hf N d (x - i) := by
  rw [F, fwdDiff_iter_eq_sum_shift, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have e1 : d + 1 + 1 - 1 - k = d + 1 - k := by omega
  have e2 : d + 1 - (d + 1 - k) = k := by omega
  rw [e1, e2, Nat.choose_symm hk', zsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_sub hk',
    show x - ((d + 1 : ℕ) : ℝ) + (((d + 1 : ℕ) : ℝ) - (k : ℝ)) = x - k by ring]
  push_cast
  ring

/-- Alternating sums are iterated forward differences. -/
lemma alt_sum (n : ℕ) (f : ℝ → ℝ) (y : ℝ) :
    ∑ i ∈ range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) * f (y + i) =
      (-1) ^ n * (fwdDiff (1 : ℝ))^[n] f y := by
  rw [fwdDiff_iter_eq_sum_shift, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [zsmul_eq_mul, nsmul_eq_mul, mul_one]
  push_cast
  have h1 : (-1 : ℝ) ^ n = (-1) ^ (n - k) * (-1) ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
  have h2 : ((-1 : ℝ) ^ (n - k)) * (-1) ^ (n - k) = 1 := by rw [← mul_pow]; norm_num
  rw [h1]
  linear_combination (-(-1 : ℝ) ^ k * (n.choose k : ℝ) * f (y + k)) * h2

lemma sum_Icc_eq_range (N : ℕ) (f : ℕ → ℝ) : ∑ k ∈ Icc 1 N, f k = ∑ k ∈ range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- Shifting a sum over `{1, …, N}` by `i ≤ d + 1`, for a function vanishing at `-d, …, -1` and
`N - d, …, N`. -/
lemma shift_sum {N d i : ℕ} (hd : d < N) (hi : i ≤ d + 1) (g : ℝ → ℝ)
    (hl : ∀ j : ℕ, 1 ≤ j → j ≤ d → g (-(j : ℝ)) = 0) (hr : ∀ j : ℕ, j ≤ d → g ((N : ℝ) - j) = 0) :
    ∑ k ∈ Icc 1 N, g ((k : ℝ) - i) = ∑ m ∈ range (N + 1), g m - if i = 0 then g 0 else 0 := by
  rw [sum_Icc_eq_range]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [sum_range_succ']; simp
  · obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
    rw [if_neg (by omega), sub_zero]
    have e1 : N = t + (N - t) := by omega
    have e2 : N + 1 = (N - t) + (t + 1) := by omega
    conv_lhs => rw [e1]
    conv_rhs => rw [e2]
    rw [sum_range_add, sum_range_add]
    have z1 : ∑ x ∈ range t, g (((x + 1 : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ)) = 0 := by
      apply sum_eq_zero
      intro x hx
      have hx' := mem_range.mp hx
      have hz := hl (t - x) (by omega) (by omega)
      have : ((t - x : ℕ) : ℝ) + x = t := by exact_mod_cast (show t - x + x = t by omega)
      convert hz using 2
      push_cast
      linarith
    have z2 : ∑ x ∈ range (t + 1), g (((N - t + x : ℕ) : ℝ)) = 0 := by
      apply sum_eq_zero
      intro x hx
      have hx' := mem_range.mp hx
      have hz := hr (t - x) (by omega)
      have : ((N - t + x : ℕ) : ℝ) + ((t - x : ℕ) : ℝ) = N := by
        exact_mod_cast (show N - t + x + (t - x) = N by omega)
      convert hz using 2
      linarith
    rw [z1, z2, zero_add, add_zero]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    push_cast
    ring

/-- Summation by parts against the kernel `F`. -/
lemma sbp {N d : ℕ} (hd : d < N) (p : ℝ → ℝ) :
    ∑ k ∈ Icc 1 N, F N d k * p k =
      ∑ m ∈ range (N + 1), Hf N d m * ((-1) ^ (d + 1) * (fwdDiff (1 : ℝ))^[d + 1] p m)
        - Hf N d 0 * p 0 := by
  have hL : ∀ i ∈ range (d + 1 + 1),
      ∑ k ∈ Icc 1 N, (-1 : ℝ) ^ i * ((d + 1).choose i : ℝ) * Hf N d ((k : ℝ) - i) * p k
        = (-1 : ℝ) ^ i * ((d + 1).choose i : ℝ) *
          (∑ m ∈ range (N + 1), Hf N d m * p (m + i) - if i = 0 then Hf N d 0 * p i else 0) := by
    intro i hi
    have hi' : i ≤ d + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hs := shift_sum hd hi' (fun y => Hf N d y * p (y + i))
      (fun j h1 h2 => by simp only [Hf_neg h1 h2, zero_mul])
      (fun j h => by simp only [Hf_right h, zero_mul])
    simp only [sub_add_cancel, zero_add] at hs
    calc ∑ k ∈ Icc 1 N, (-1 : ℝ) ^ i * ((d + 1).choose i : ℝ) * Hf N d ((k : ℝ) - i) * p k
        = (-1 : ℝ) ^ i * ((d + 1).choose i : ℝ) * ∑ k ∈ Icc 1 N, Hf N d ((k : ℝ) - i) * p k := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hs]
  have hite : ∑ i ∈ range (d + 1 + 1), (-1 : ℝ) ^ i * ((d + 1).choose i : ℝ) *
      (if i = 0 then Hf N d 0 * p i else 0) = Hf N d 0 * p 0 := by
    rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => by simp at h)]
    simp
  calc ∑ k ∈ Icc 1 N, F N d k * p k
      = ∑ i ∈ range (d + 1 + 1), ∑ k ∈ Icc 1 N,
          (-1 : ℝ) ^ i * ((d + 1).choose i : ℝ) * Hf N d ((k : ℝ) - i) * p k := by
        simp_rw [F_sum, sum_mul]; exact sum_comm
    _ = ∑ i ∈ range (d + 1 + 1), (-1 : ℝ) ^ i * ((d + 1).choose i : ℝ) *
          (∑ m ∈ range (N + 1), Hf N d m * p (m + i) - if i = 0 then Hf N d 0 * p i else 0) :=
        sum_congr rfl hL
    _ = ∑ i ∈ range (d + 1 + 1), (-1 : ℝ) ^ i * ((d + 1).choose i : ℝ) *
          ∑ m ∈ range (N + 1), Hf N d m * p (m + i) - Hf N d 0 * p 0 := by
        simp_rw [mul_sub]; rw [sum_sub_distrib, hite]
    _ = _ := by
        congr 1
        simp_rw [← alt_sum, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun m _ => by ring

lemma fwdDiff_F (N d : ℕ) : (fwdDiff (1 : ℝ))^[d + 1] (F N d) = 0 := by
  have hF : F N d = fun x => (fwdDiff (1 : ℝ))^[d + 1] (Hf N d) (x + (-((d + 1 : ℕ) : ℝ))) := by
    funext x; rw [F, sub_eq_add_neg]
  have hz : (fwdDiff (1 : ℝ))^[d + 1 + (d + 1)] (Hf N d) = 0 :=
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := Hpoly N d)
      (by have := Hpoly_natDegree N d; omega)
  funext y
  rw [hF, fwdDiff_iter_comp_add, ← Function.iterate_add_apply, hz]
  rfl

lemma F_zero (N d : ℕ) : F N d 0 = Hf N d 0 + (-1) ^ (d + 1) * Hf N d (-((d + 1 : ℕ) : ℝ)) := by
  rw [F_sum, sum_range_succ, sum_range_succ', sum_eq_zero]
  · simp
  · intro i hi
    have hi' := mem_range.mp hi
    rw [zero_sub, Hf_neg (by omega) (by omega), mul_zero]

/-! ## The certificate -/

/-- The reproducing weights `w_k = -F(k)/H(0)`. -/
noncomputable def wt (N d : ℕ) (k : ℕ) : ℝ := -F N d k / Hf N d 0

theorem wt_moment {N d : ℕ} (hd : d < N) {m : ℕ} (hm : m ≤ d) :
    ∑ k ∈ Icc 1 N, wt N d k * (k : ℝ) ^ m = if m = 0 then 1 else 0 := by
  have hH := Hf_zero_pos hd
  have h := sbp hd (fun x : ℝ => x ^ m)
  rw [fwdDiff_iter_pow_eq_zero_of_lt (by omega)] at h
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_sub] at h
  calc ∑ k ∈ Icc 1 N, wt N d k * (k : ℝ) ^ m
      = -(∑ k ∈ Icc 1 N, F N d k * (k : ℝ) ^ m) / Hf N d 0 := by
        rw [neg_div, sum_div, ← sum_neg_distrib]
        refine sum_congr rfl fun k _ => ?_
        unfold wt; ring
    _ = (0 : ℝ) ^ m := by rw [h, neg_neg]; field_simp
    _ = _ := by
        split_ifs with h0
        · simp [h0]
        · exact zero_pow h0

theorem wt_sq_sum {N d : ℕ} (hd : d < N) : ∑ k ∈ Icc 1 N, wt N d k ^ 2 = K N d := by
  have h := sbp hd (F N d)
  rw [fwdDiff_F] at h
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_sub] at h
  have e1 : ∑ k ∈ Icc 1 N, wt N d k ^ 2 = (∑ k ∈ Icc 1 N, F N d k * F N d k) / Hf N d 0 ^ 2 := by
    rw [sum_div]; refine sum_congr rfl fun k _ => ?_; unfold wt; ring
  have hs2 : ((-1 : ℝ) ^ d) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hs : (-1 : ℝ) ^ (d + 1) * ((-1) ^ d * d.factorial * num N (d + 1))
      = -(d.factorial * num N (d + 1)) := by
    rw [pow_succ]
    linear_combination (-(d.factorial : ℝ) * num N (d + 1)) * hs2
  have hA : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have hD : den N (d + 1) ≠ 0 := (den_pos (by omega)).ne'
  rw [e1, h, F_zero, Hf_top, hs, Hf_zero, K_closed hd, P_eq]
  field_simp
  ring

/-- The Christoffel bound `q(0)^2 ≤ K N d ∑_{k=1}^{N} q(k)^2` holds for every `d < N`. -/
theorem christoffel {N d : ℕ} (hd : d < N) : ChristoffelBound N d :=
  christoffel_of_cert (wt N d) (fun _ hm => wt_moment hd hm) (wt_sq_sum hd).le

/-- Search lower bound with no further hypothesis: a real polynomial of degree at most `d < N` with
`r(0) = 1` and `|r(k)| ≤ √ε` on `{1, …, N}` forces `1/ε ≤ N (P N d - 1) < N exp ((d+1)^2/(N-d))`. -/
theorem search_lower_bound_uncond {N d : ℕ} (hd : d < N) {r : ℝ[X]}
    (hr : r.natDegree ≤ d) (h0 : r.eval 0 = 1) {ε : ℝ} (hε : 0 < ε)
    (hk : ∀ k ∈ Icc 1 N, |r.eval (k : ℝ)| ≤ √ε) :
    1 / ε ≤ N * (P N d - 1) ∧ 1 / ε < N * exp (((d : ℝ) + 1) ^ 2 / ((N : ℝ) - d)) :=
  search_lower_bound hd (christoffel hd) hr h0 hε hk

/-- Approximate degree of OR with no further hypothesis: `(1 - ε)^2 ≤ N (P N d - 1) ε^2`. -/
theorem or_degree_lower_uncond {N d : ℕ} (hd : d < N) {r : ℝ[X]}
    (hr : r.natDegree ≤ d) {ε : ℝ} (hε : ε < 1) (h0 : 1 - ε ≤ r.eval 0)
    (hk : ∀ k ∈ Icc 1 N, |r.eval (k : ℝ)| ≤ ε) : (1 - ε) ^ 2 ≤ N * (P N d - 1) * ε ^ 2 :=
  or_degree_lower hd (christoffel hd) hr hε h0 hk

/-! ## Non-vacuity -/

/-- The constant `K 8 2` cannot be lowered: the kernel `(5x^2 - 51x + 109)/56` attains equality. -/
theorem christoffel_sharp_8_2 : ∃ q : ℝ[X], q.natDegree ≤ 2 ∧
    0 < ∑ k ∈ Icc (1 : ℕ) 8, (q.eval (k : ℝ)) ^ 2 ∧
    (q.eval 0) ^ 2 = K 8 2 * ∑ k ∈ Icc (1 : ℕ) 8, (q.eval (k : ℝ)) ^ 2 := by
  have hI : Icc (1 : ℕ) 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide
  refine ⟨C (5 / 56) * X ^ 2 + C (-51 / 56) * X + C (109 / 56), natDegree_quadratic_le, ?_, ?_⟩
  · rw [hI]; simp; norm_num
  · rw [K_8_2, hI]; simp; norm_num

/-- The hypotheses of `search_lower_bound_uncond` can hold, and its conclusion excludes small `ε`. -/
theorem search_lower_bound_uncond_content :
    (∃ r : ℝ[X], r.natDegree ≤ 2 ∧ r.eval 0 = 1 ∧ ∀ k ∈ Icc (1 : ℕ) 8, |r.eval (k : ℝ)| ≤ √1) ∧
      ¬ (1 / (1 / 100 : ℝ) ≤ 8 * (P 8 2 - 1)) :=
  ⟨⟨C 1, by simp, by simp, fun k _ => by simp⟩, search_lower_bound_content.2⟩

end SmallErrorSearch
