import Mathlib

/-!
# Normalized Chebyshev factors on `[w, N]`

For `0 ≤ w < N` and `m ≥ 1` the polynomial `T_m(1 - 2(x - w)/(N - w))`, normalized to the value `1` at
`x = 0`, is the product `∏_{k<m} (1 - x/c_k)` over its zeros
`c_k = w + (N - w)(1 - cos θ_k)/2`, `θ_k = (2k+1)π/(2m)`.

* `T_eval_eq_prod`: `T_m(y) = 2^{m-1} ∏_{k<m} (y - cos θ_k)`.
* `T_eval_ge`: `T_m((1 + a²)/(1 - a²)) ≥ exp(2am)/2` for `0 ≤ a < 1`.
* `factor_bound`: `∏_k |1 - x/c_k| ≤ 2 exp(-2m√(w/N))` for every `x ∈ [w, N]`.
* `count_ge`: at least `(2m/π)√((t - w)/N) - 1/2` of the zeros lie in `(0, t]`.
-/

open Finset Real Polynomial Polynomial.Chebyshev

namespace SmallErrorSearch.UB

/-- The angles `θ_k = (2k+1)π/(2m)`. -/
noncomputable def ang (m k : ℕ) : ℝ := (2 * k + 1) * π / (2 * m)

/-- The zeros `c_k = w + (N - w)(1 - cos θ_k)/2` of `T_m(1 - 2(x - w)/(N - w))`. -/
noncomputable def cz (N w : ℝ) (m k : ℕ) : ℝ := w + (N - w) * (1 - cos (ang m k)) / 2

lemma ang_pos {m k : ℕ} (hk : k < m) : 0 < ang m k := by
  unfold ang
  have : (0 : ℝ) < m := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hk)
  positivity

lemma ang_lt_pi {m k : ℕ} (hk : k < m) : ang m k < π := by
  unfold ang
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hk)
  have h1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [pi_pos]

lemma cos_ang_lt_one {m k : ℕ} (hk : k < m) : cos (ang m k) < 1 := by
  have := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (ang_lt_pi hk).le (ang_pos hk)
  simpa using this

lemma cz_pos {N w : ℝ} (hw : 0 ≤ w) (hwN : w < N) {m k : ℕ} (hk : k < m) : 0 < cz N w m k := by
  unfold cz
  have h1 := cos_ang_lt_one hk
  have : 0 < (N - w) * (1 - cos (ang m k)) / 2 :=
    div_pos (mul_pos (by linarith) (by linarith)) two_pos
  linarith

/-- Product form of `T_m` over its zeros `cos θ_k`. -/
theorem T_eval_eq_prod {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    (T ℝ m).eval y = 2 ^ (m - 1) * ∏ k ∈ range m, (y - cos (ang m k)) := by
  have hinj : Set.InjOn (fun k : ℕ => cos ((2 * k + 1) * π / (2 * m))) (range m) :=
    (Finset.range m).nodup_map_iff_injOn.mp (roots_T_real_nodup m)
  have hroots := roots_T_real m
  have hcard : Multiset.card (T ℝ m).roots = (T ℝ m).natDegree := by
    rw [hroots, natDegree_T, Int.natAbs_natCast, Finset.card_val,
      Finset.card_image_of_injOn hinj, Finset.card_range]
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [← h, eval_mul, eval_C, eval_multiset_prod, leadingCoeff_T, Int.natAbs_natCast, hroots,
    Multiset.map_map]
  congr 1
  rw [← Finset.prod_eq_multiset_prod, Finset.prod_image hinj]
  apply prod_congr rfl
  intro k _
  simp [ang]

/-- `T_m((1 + a²)/(1 - a²)) ≥ exp(2am)/2`, from `T_m(cosh u) = cosh(mu)` with
`u = log((1 + a)/(1 - a)) ≥ 2a`. -/
theorem T_eval_ge (m : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    exp (2 * a * m) / 2 ≤ (T ℝ m).eval ((1 + a ^ 2) / (1 - a ^ 2)) := by
  set u := log (1 + a) - log (1 - a) with hudef
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 - a := by linarith
  have hu : 2 * a ≤ u := by
    have hs := hasSum_log_sub_log_of_abs_lt_one (x := a) (by rw [abs_of_nonneg ha0]; exact ha1)
    have := le_hasSum hs 0 (fun j _ =>
      mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (pow_nonneg ha0 _))
    simpa using this
  have e1 : exp u = (1 + a) / (1 - a) := by
    rw [hudef, ← log_div h1.ne' h2.ne']
    exact exp_log (div_pos h1 h2)
  have hcosh : cosh u = (1 + a ^ 2) / (1 - a ^ 2) := by
    rw [cosh_eq, exp_neg, e1]
    have h3 : (1 : ℝ) - a ^ 2 ≠ 0 := by nlinarith
    have h1' : (1 : ℝ) + a ≠ 0 := h1.ne'
    have h2' : (1 : ℝ) - a ≠ 0 := h2.ne'
    field_simp
    ring
  rw [← hcosh, T_real_cosh, cosh_eq]
  have hle : exp (2 * a * m) ≤ exp (((m : ℤ) : ℝ) * u) := by
    apply exp_le_exp.mpr
    push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have := exp_pos (-(((m : ℤ) : ℝ) * u))
  linarith

/-- A normalized Chebyshev factor on `[w, N]` is at most `2 exp(-2m√(w/N))` in absolute value on `[w, N]`. -/
theorem factor_bound {N w : ℝ} (hw : 0 ≤ w) (hwN : w < N) {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx1 : w ≤ x) (hx2 : x ≤ N) :
    ∏ k ∈ range m, |1 - x / cz N w m k| ≤ 2 * exp (-(2 * √(w / N) * m)) := by
  have hNw : 0 < N - w := by linarith
  have hN : 0 < N := by linarith
  set ℓ : ℝ → ℝ := fun y => 1 - 2 * (y - w) / (N - w) with hℓ
  set a := √(w / N) with hadef
  have ha0 : 0 ≤ a := sqrt_nonneg _
  have ha2 : a ^ 2 = w / N := sq_sqrt (div_nonneg hw hN.le)
  have ha1 : a < 1 := by
    have : w / N < 1 := (div_lt_one hN).mpr hwN
    nlinarith
  have hl0 : ℓ 0 = (1 + a ^ 2) / (1 - a ^ 2) := by
    simp only [hℓ]
    rw [ha2]
    have : N - w ≠ 0 := hNw.ne'
    have : N ≠ 0 := hN.ne'
    have : 1 - w / N ≠ 0 := by
      have : w / N < 1 := (div_lt_one hN).mpr hwN
      linarith
    field_simp
    ring
  have hl0ge : 1 ≤ ℓ 0 := by
    simp only [hℓ]
    have : 0 ≤ 2 * (0 - w) / (N - w) * (-1) := by
      rw [mul_neg_one, neg_nonneg]
      apply div_nonpos_of_nonpos_of_nonneg (by linarith) hNw.le
    linarith
  have hfac : ∀ k ∈ range m,
      1 - x / cz N w m k = (ℓ x - cos (ang m k)) / (ℓ 0 - cos (ang m k)) := by
    intro k hk
    have hc := cz_pos hw hwN (mem_range.mp hk)
    have hNw' : N - w ≠ 0 := hNw.ne'
    have e1 : ℓ 0 - cos (ang m k) = 2 * cz N w m k / (N - w) := by
      simp only [hℓ, cz]; field_simp; ring
    have e2 : ℓ x - cos (ang m k) = 2 * (cz N w m k - x) / (N - w) := by
      simp only [hℓ, cz]; field_simp; ring
    rw [e1, e2, div_div_div_cancel_right₀ hNw', mul_div_mul_left _ _ two_ne_zero, sub_div,
      div_self hc.ne']
  have hT := T_eval_ge m ha0 ha1
  rw [← hl0] at hT
  have hTpos : 0 < (T ℝ m).eval (ℓ 0) := lt_of_lt_of_le (by positivity) hT
  have hprod : ∏ k ∈ range m, (1 - x / cz N w m k) = (T ℝ m).eval (ℓ x) / (T ℝ m).eval (ℓ 0) := by
    rw [prod_congr rfl hfac, prod_div_distrib, T_eval_eq_prod hm, T_eval_eq_prod hm]
    have : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ this]
  have hlx : |ℓ x| ≤ 1 := by
    have hq0 : 0 ≤ (x - w) / (N - w) := div_nonneg (by linarith) hNw.le
    have hq1 : (x - w) / (N - w) ≤ 1 := (div_le_one hNw).mpr (by linarith)
    have : ℓ x = 1 - 2 * ((x - w) / (N - w)) := by simp only [hℓ]; ring
    rw [this, abs_le]
    constructor <;> linarith
  have hTx := abs_eval_T_real_le_one (m : ℤ) hlx
  rw [← abs_prod, hprod, abs_div, abs_of_pos hTpos, div_le_iff₀ hTpos]
  have key : 1 ≤ 2 * exp (-(2 * a * m)) * (T ℝ m).eval (ℓ 0) := by
    have := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 2 * exp (-(2 * a * m)))
    have e : 2 * exp (-(2 * a * m)) * (exp (2 * a * m) / 2) = 1 := by
      rw [exp_neg]; field_simp
    linarith
  linarith

/-- At least `(2m/π)√((t - w)/N) - 1/2` of the zeros `c_k` lie at or below `t`. -/
theorem count_ge {N w t : ℝ} (hN : 0 < N) (hw : 0 ≤ w) (hwt : w ≤ t) {m : ℕ}
    (hY : 2 * m / π * √((t - w) / N) ≤ m) :
    2 * m / π * √((t - w) / N) - 1 / 2 ≤ (#((range m).filter (fun k => cz N w m k ≤ t)) : ℝ) := by
  set Y := 2 * m / π * √((t - w) / N) with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have key : ∀ k : ℕ, k < m → (k : ℝ) + 1 / 2 ≤ Y → cz N w m k ≤ t := by
    intro k hk hkY
    have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hk)
    have hθ0 : 0 ≤ ang m k := (ang_pos hk).le
    have hpi := pi_pos
    have hθ : ang m k ≤ 2 * √((t - w) / N) := by
      unfold ang
      rw [div_le_iff₀ (by positivity)]
      have h' : ((k : ℝ) + 1 / 2) * π ≤ 2 * m * √((t - w) / N) := by
        have := mul_le_mul_of_nonneg_right hkY hpi.le
        calc ((k : ℝ) + 1 / 2) * π ≤ Y * π := this
          _ = 2 * m * √((t - w) / N) := by rw [hYdef]; field_simp
      linarith
    have hsq : ang m k ^ 2 ≤ 4 * ((t - w) / N) := by
      have := pow_le_pow_left₀ hθ0 hθ 2
      rw [mul_pow, sq_sqrt (div_nonneg (by linarith) hN.le)] at this
      linarith
    have hcos := one_sub_sq_div_two_le_cos (x := ang m k)
    have hc : 0 ≤ 1 - cos (ang m k) := by linarith [cos_le_one (ang m k)]
    have hNw : N - w ≤ N := by linarith
    unfold cz
    have h2 : (N - w) * (1 - cos (ang m k)) ≤ N * (ang m k ^ 2 / 2) := by
      by_cases hNw0 : 0 ≤ N - w
      · calc (N - w) * (1 - cos (ang m k)) ≤ N * (1 - cos (ang m k)) :=
              mul_le_mul_of_nonneg_right hNw hc
          _ ≤ N * (ang m k ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hN.le
      · push_neg at hNw0
        have : (N - w) * (1 - cos (ang m k)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hNw0.le hc
        have : 0 ≤ N * (ang m k ^ 2 / 2) := by positivity
        linarith
    have h3 : N * ang m k ^ 2 ≤ 4 * (t - w) := by
      have := mul_le_mul_of_nonneg_left hsq hN.le
      have e : N * (4 * ((t - w) / N)) = 4 * (t - w) := by field_simp
      linarith
    nlinarith
  set n := min m ⌊Y + 1 / 2⌋₊ with hn
  have hsub : range n ⊆ (range m).filter (fun k => cz N w m k ≤ t) := by
    intro k hk
    rw [mem_range] at hk
    rw [mem_filter, mem_range]
    have hkm : k < m := lt_of_lt_of_le hk (min_le_left _ _)
    refine ⟨hkm, key k hkm ?_⟩
    have hk2 : k + 1 ≤ ⌊Y + 1 / 2⌋₊ := Nat.succ_le_of_lt (lt_of_lt_of_le hk (min_le_right _ _))
    have := (Nat.le_floor_iff (by positivity)).mp hk2
    push_cast at this
    linarith
  have hcard : (n : ℝ) ≤ (#((range m).filter (fun k => cz N w m k ≤ t)) : ℝ) := by
    have := card_le_card hsub
    rw [card_range] at this
    exact_mod_cast this
  have hnY : Y - 1 / 2 ≤ n := by
    rcases min_cases m ⌊Y + 1 / 2⌋₊ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hn, h]; linarith
    · rw [hn, h]
      have := Nat.lt_floor_add_one (Y + 1 / 2)
      linarith
  linarith

end SmallErrorSearch.UB
