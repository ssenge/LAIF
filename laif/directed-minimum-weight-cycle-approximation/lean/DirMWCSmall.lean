import Mathlib

/-!
# Counting steps for small minimum cycle weight

* `length_le_sum`: a list of positive natural numbers has at most as many entries as its sum, so a
  cycle of weight at most `g` with positive integer weights has at most `g` arcs.
* `split_survival`: if each of `d ≤ c' L` splits keeps a set with probability at least
  `exp (-(1 / (c g L)) * g)`, the product is at least `exp (-(c' / c))`.
* `first_scale`: for `OPT ≥ 1` the first power of two `2 ^ J` with `2 ^ J ≥ OPT` is below `2 OPT`.
* `sum_scales_lt`: the guesses `1, 2, …, 2 ^ J` sum to less than `2 · 2 ^ J`, hence less than
  `4 OPT` for that `J`.
-/

namespace DirMWCSmall

theorem length_le_sum (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha : 1 ≤ a := h a (by simp)
    have ht : t.length ≤ t.sum := ih (fun x hx => h x (by simp [hx]))
    omega

theorem split_survival (c c' g L : ℝ) (hc : 0 < c) (hg : 0 < g) (hL : 0 < L) (d : ℕ)
    (hd : (d : ℝ) ≤ c' * L) :
    Real.exp (-(c' / c)) ≤ Real.exp (-(1 / (c * g * L)) * g) ^ d := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h1 : (d : ℝ) * (-(1 / (c * g * L)) * g) = -((d : ℝ) / (c * L)) := by
    field_simp
  rw [h1, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hc]
  nlinarith

theorem first_scale (OPT : ℕ) (h : 1 ≤ OPT) :
    OPT ≤ 2 ^ Nat.clog 2 OPT ∧ 2 ^ Nat.clog 2 OPT < 2 * OPT := by
  refine ⟨Nat.le_pow_clog (by norm_num) OPT, ?_⟩
  rcases Nat.lt_or_ge 1 OPT with h1 | h1
  · have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h1
    have hpos : 0 < Nat.clog 2 OPT := Nat.clog_pos (by norm_num) h1
    have : 2 ^ Nat.clog 2 OPT = 2 * 2 ^ (Nat.clog 2 OPT).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
    omega
  · have : OPT = 1 := by omega
    subst this
    simp

theorem sum_scales (J : ℕ) : (∑ j ∈ Finset.range (J + 1), 2 ^ j) + 1 = 2 * 2 ^ J := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem sum_scales_lt (OPT : ℕ) (h : 1 ≤ OPT) :
    ∑ j ∈ Finset.range (Nat.clog 2 OPT + 1), 2 ^ j < 4 * OPT := by
  have h1 := sum_scales (Nat.clog 2 OPT)
  have h2 := (first_scale OPT h).2
  omega

/-! ## Non-vacuity -/

/-- `length_le_sum` needs positive entries: it fails for the list `[0]`. -/
theorem length_le_sum_content : ¬ (([0] : List ℕ).length ≤ ([0] : List ℕ).sum) := by decide

/-- `split_survival` applies at `c = c' = g = L = 1`, `d = 1`, and its bound fails for `d = 2`
splits at the same parameters. -/
theorem split_survival_nonvacuous :
    Real.exp (-(1 / 1)) ≤ Real.exp (-(1 / (1 * 1 * 1)) * 1) ^ 1 ∧
    ¬ (Real.exp (-(1 / 1)) ≤ Real.exp (-(1 / (1 * 1 * 1)) * 1) ^ 2) := by
  refine ⟨split_survival 1 1 1 1 one_pos one_pos one_pos 1 (by norm_num), ?_⟩
  rw [← Real.exp_nat_mul, not_le]
  apply Real.exp_lt_exp.mpr
  norm_num

/-- `first_scale` at `OPT = 5`: the first guess is `8`, and `5 ≤ 8 < 10`. -/
theorem first_scale_nonvacuous : 2 ^ Nat.clog 2 5 = 8 := by
  have h := first_scale 5 (by norm_num)
  have h3 : Nat.clog 2 5 = 3 := by
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow (by norm_num)
    · by_contra hc
      have : 2 ^ Nat.clog 2 5 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  rw [h3]; norm_num

end DirMWCSmall
