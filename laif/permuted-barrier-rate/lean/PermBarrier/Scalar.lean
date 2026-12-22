import PermBarrier.Defs

/-!
# Elementary facts on the rectifier
-/

namespace PermBarrier

/-- The defect of additivity of the rectifier. -/
noncomputable def gg (α β : ℝ) : ℝ := relu α + relu β - relu (α + β)

lemma relu_mul {c : ℝ} (hc : 0 ≤ c) (y : ℝ) : relu (c * y) = c * relu y := by
  unfold relu; rw [mul_max_of_nonneg _ _ hc]; simp

lemma gg_eq (α β : ℝ) : gg α β = if α * β < 0 then min |α| |β| else 0 := by
  by_cases h : α * β < 0
  · rw [if_pos h]
    rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · unfold gg relu
      rw [abs_of_pos h1, abs_of_neg h2]
      rcases le_total 0 (α + β) with h3 | h3
      · rw [max_eq_left h3, max_eq_left h1.le, max_eq_right h2.le]
        rcases le_total α (-β) with h4 | h4
        · rw [min_eq_left h4]; linarith
        · rw [min_eq_right h4]; linarith
      · rw [max_eq_right h3, max_eq_left h1.le, max_eq_right h2.le]
        rcases le_total α (-β) with h4 | h4
        · rw [min_eq_left h4]; linarith
        · rw [min_eq_right h4]; linarith
    · unfold gg relu
      rw [abs_of_neg h1, abs_of_pos h2]
      rcases le_total 0 (α + β) with h3 | h3
      · rw [max_eq_left h3, max_eq_right h1.le, max_eq_left h2.le]
        rcases le_total (-α) β with h4 | h4
        · rw [min_eq_left h4]; linarith
        · rw [min_eq_right h4]; linarith
      · rw [max_eq_right h3, max_eq_right h1.le, max_eq_left h2.le]
        rcases le_total (-α) β with h4 | h4
        · rw [min_eq_left h4]; linarith
        · rw [min_eq_right h4]; linarith
  · rw [if_neg h]
    have h' : 0 ≤ α * β := not_lt.mp h
    unfold gg relu
    rcases mul_nonneg_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [max_eq_left h1, max_eq_left h2, max_eq_left (add_nonneg h1 h2)]; ring
    · rw [max_eq_right h1, max_eq_right h2, max_eq_right (add_nonpos h1 h2)]; ring

lemma gg_nonneg (α β : ℝ) : 0 ≤ gg α β := by
  rw [gg_eq]; split_ifs
  · exact le_min (abs_nonneg _) (abs_nonneg _)
  · exact le_rfl

lemma gg_le_min (α β : ℝ) : gg α β ≤ min |α| |β| := by
  rw [gg_eq]; split_ifs
  · exact le_rfl
  · exact le_min (abs_nonneg _) (abs_nonneg _)

lemma gg_same (c e y : ℝ) (hc : 0 ≤ c) (he : 0 ≤ e) : gg (c * y) (e * y) = 0 := by
  rw [gg_eq, if_neg]
  push_neg
  nlinarith [mul_nonneg hc he, sq_nonneg y, mul_nonneg (mul_nonneg hc he) (sq_nonneg y)]

lemma gg_flip (a b : ℝ) : gg a b + gg a (-b) = min |a| |b| := by
  rw [gg_eq, gg_eq]
  by_cases h : a * b < 0
  · have : ¬ a * (-b) < 0 := by nlinarith
    rw [if_pos h, if_neg this]; simp
  · by_cases h2 : a * (-b) < 0
    · rw [if_neg h, if_pos h2]; simp
    · rw [if_neg h, if_neg h2]
      have : a * b = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h0 | h0 <;> simp [h0]

lemma gg_scale {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (a b : ℝ) :
    min c e * gg a b ≤ gg (c * a) (e * b) := by
  rw [gg_eq, gg_eq]
  by_cases h : a * b < 0
  · rw [if_pos h]
    by_cases h2 : (c * a) * (e * b) < 0
    · rw [if_pos h2, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg he]
      rcases le_total c e with hce | hce
      · rw [min_eq_left hce]
        calc c * min |a| |b| ≤ min (c * |a|) (e * |b|) := by
              apply le_min
              · exact mul_le_mul_of_nonneg_left (min_le_left _ _) hc
              · calc c * min |a| |b| ≤ e * min |a| |b| :=
                      mul_le_mul_of_nonneg_right hce (le_min (abs_nonneg _) (abs_nonneg _))
                  _ ≤ e * |b| := mul_le_mul_of_nonneg_left (min_le_right _ _) he
          _ = _ := rfl
      · rw [min_eq_right hce]
        apply le_min
        · calc e * min |a| |b| ≤ c * min |a| |b| :=
                mul_le_mul_of_nonneg_right hce (le_min (abs_nonneg _) (abs_nonneg _))
            _ ≤ c * |a| := mul_le_mul_of_nonneg_left (min_le_left _ _) hc
        · exact mul_le_mul_of_nonneg_left (min_le_right _ _) he
    · rw [if_neg h2]
      have hz : c * e = 0 := by
        by_contra hne
        have hc0 : 0 < c := lt_of_le_of_ne hc (fun h0 => hne (by rw [← h0]; ring))
        have he0 : 0 < e := lt_of_le_of_ne he (fun h0 => hne (by rw [← h0]; ring))
        apply h2
        nlinarith [mul_pos hc0 he0]
      rcases mul_eq_zero.mp hz with h0 | h0
      · subst h0; simp [min_eq_left he]
      · subst h0; simp [min_eq_right hc]
  · rw [if_neg h]
    simp only [mul_zero]
    split_ifs
    · positivity
    · exact le_rfl

end PermBarrier
