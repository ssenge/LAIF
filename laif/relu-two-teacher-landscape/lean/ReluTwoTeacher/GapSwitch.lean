import ReluTwoTeacher.GapProjection

namespace ReluTwoTeacher

open Real

theorem switch_negative {h d p : ℝ} (hp : 0 < h) (hh : h < π)
    (hn : d ≠ 0 ∨ p ≠ 0) (hs : 0 ≤ p) (hq : cA h*d + cB h*p ≤ p) : d < 0 := by
  obtain ⟨_,ha,hb,_,_⟩ := coeff_pos hp hh
  by_contra! hd
  rcases hn with hd' | hp'
  · linarith only [hq, mul_pos ha (lt_of_le_of_ne hd (Ne.symm hd')),
      mul_nonneg (sub_pos.mpr hb).le hs]
  · linarith only [hq, mul_nonneg ha.le hd,
      mul_pos (sub_pos.mpr hb) (lt_of_le_of_ne hs (Ne.symm hp'))]

private lemma switch_bound {a b l j d p : ℝ} (ha : 0 < a) (hl : 0 < l)
    (hp : 0 < p) (hq : a*d + b*p ≤ p) (he : 0 < (b-1)*l - a*j) :
    0 < -l*d - j*p := by
  refine pos_of_mul_pos_right ?_ ha.le
  linarith only [mul_le_mul_of_nonneg_right hq hl.le, mul_pos he hp]

theorem switch_far {h d p : ℝ} (hp : 0 < h) (hh : h < π)
    (hd : d < 0) (hq : cA h*d + cB h*p ≤ |p|) :
    0 < -cL h*d - cJ h*p := by
  obtain ⟨_,ha,_,hl,hj⟩ := coeff_pos hp hh
  rcases le_or_gt p 0 with h | h
  · linarith only [mul_neg_of_pos_of_neg hl hd, mul_nonpos_of_nonneg_of_nonpos hj.le h]
  · rw [abs_of_pos h] at hq
    exact switch_bound ha hl h hq (coeff_two hp hh)

private lemma short_determinant {h : ℝ} (hp : 0 < h) (hh : h ≤ π/2) :
    0 < (cB h - 1) * (cL h - sin h) - cA h * (cJ h + cos h) := by
  have hu : h < π := by linarith
  have hs := sin_pos_of_pos_of_lt_pi hp hu
  have hd := (coeff_pos hp hu).1
  have ht : 0 ≤ π - 2*h := by linarith
  calc
    0 < sin h + π * sin h * (π - 2*h) / dl h := by positivity
    _ = _ := by
      unfold cB cL cA cJ
      field_simp
      <;> unfold dl
      <;> ring

/-- On a switch of length at most a right angle the far endpoint exceeds the
absolute normal component whenever the start satisfies the sector bound and d < 0. -/
theorem switch_short {h d p : ℝ} (hp : 0 < h) (hh : h ≤ π/2)
    (hd : d < 0) (hq : cA h*d + cB h*p ≤ |p|) :
    |cos h*p - sin h*d| < -cL h*d - cJ h*p := by
  have hu : h < π := by linarith
  obtain ⟨hΔ,ha,_,hl,_⟩ := coeff_pos hp hu
  have hs := sin_pos_of_pos_of_lt_pi hp hu
  have hj := coeff_three hp hh
  have hk := cos_nonneg_of_mem_Icc (x := h) ⟨by linarith,hh⟩
  have hls : sin h < cL h := by
    unfold cL
    rw [div_mul_eq_mul_div, lt_div_iff₀ hΔ]
    have he : dl h < π*h := by
      unfold dl
      linarith only [sq_nonneg (sin h), mul_lt_mul_of_pos_right hu hp]
    linarith only [mul_lt_mul_of_pos_left he hs]
  rcases le_or_gt p 0 with hn | hn
  · have h₁ := mul_neg_of_pos_of_neg (sub_pos.mpr hls) hd
    have h₂ := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ cJ h - cos h by linarith [cos_le_one h]) hn
    have h₃ := mul_nonpos_of_nonneg_of_nonpos (add_nonneg (show 0 ≤ cJ h by linarith) hk) hn
    have h₄ := mul_neg_of_pos_of_neg (add_pos hl hs) hd
    apply abs_lt.mpr
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  · rw [abs_of_pos hn] at hq
    rw [abs_of_pos (sub_pos.mpr ((mul_neg_of_pos_of_neg hs hd).trans_le
      (mul_nonneg hk hn.le)))]
    linarith only [switch_bound ha (sub_pos.mpr hls) hn hq (short_determinant hp hh)]

end ReluTwoTeacher
